#!/usr/bin/env python3
"""Independent endpoint/interpolation checks for the finite W animation.

Run from the repository root:
  python3 -B proofs/animations/sweeping-parallel-bands/review/check_w.py

This checks a finite illustration, not the general theorem. No source files
are modified. Unique pixel identities distinguish all cells, so endpoint
comparisons are stronger than comparing only the two fluid colors.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--renderer', type=Path, default=Path(__file__).resolve().parents[1] / 'render_w.py')
    parser.add_argument('--report', type=Path, default=Path(__file__).with_name(
        'results.json'))
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location('w_review', args.renderer)
    w = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = w
    spec.loader.exec_module(w)

    n = w.N
    xx, yy = np.meshgrid((np.arange(n)+.5)/n, (np.arange(n)+.5)/n)
    points = np.column_stack((xx.ravel(), yy.ravel()))
    identities = np.arange(n*n).reshape(n, n)
    chosen = []
    for kind in 'SQET':
        for ell in ([w.F(0)] if kind == 'S' else [w.H, w.COARSE]):
            chosen.append(next(e for e in w.EVENTS if e.kind == kind and e.ell == ell))

    cases = []
    for event in chosen:
        for direction in (-1, 1):
            inverse_points = w.map_points(points, event, -direction)
            expected = identities[
                np.floor(inverse_points[:, 1]*n).astype(int) % n,
                np.floor(inverse_points[:, 0]*n).astype(int) % n,
            ].reshape(n, n)
            actual = w.endpoint(identities, event, direction)
            endpoint_errors = int(np.count_nonzero(expected != actual))
            assert endpoint_errors == 0, (event, direction, endpoint_errors)

            close = w.transition(identities, event, 1-1e-10, direction)
            interpolation_errors = int(np.count_nonzero(close != actual))
            assert interpolation_errors == 0, (event, direction, interpolation_errors)

            sample = points[::97]
            near = w.partial_points(sample, event, 1-1e-10, direction)
            exact = w.map_points(sample, event, direction)
            difference = np.abs(near-exact)
            distance = np.minimum(difference, 1-difference)
            maximum_error = float(np.max(distance))
            assert maximum_error < 1e-8, (event, direction, maximum_error)
            cases.append({
                'kind': event.kind, 'ell': str(event.ell),
                'e': str(event.e), 'direction': direction,
                'raster_point_endpoint_mismatches': endpoint_errors,
                'near_end_raster_mismatches': interpolation_errors,
                'near_end_tracer_max_error': maximum_error,
            })

    finer_supports = []
    for event in w.EVENTS:
        if w.FOCUS_T1 < event.label < w.FOCUS_T2 and event.kind != 'S':
            if event.kind == 'Q':
                left, right = event.e-event.ell, event.e
            elif event.kind == 'E':
                left, right = event.e-event.ell/2, event.e+3*event.ell/2
            else:
                left, right = event.e-event.ell/2, event.e
            assert w.FOCUS_E <= left and right <= w.FOCUS_E+w.COARSE
            finer_supports.append({
                'kind': event.kind, 'label': str(event.label),
                'left': str(left), 'right': str(right),
            })

    tracers = np.array([
        [float(w.FOCUS_E-w.COARSE/4), .2],
        [float(w.FOCUS_E+5*w.COARSE/4), .2],
    ])
    start = tracers.copy()
    for event in w.EVENTS:
        opening_exchange = (event.label == w.FOCUS_T1 and event.kind == 'E'
                            and event.ell == w.COARSE)
        if opening_exchange or w.FOCUS_T1 < event.label <= w.FOCUS_T2:
            tracers = w.map_points(tracers, event)
    assert np.allclose(tracers[:, 0], start[:, 0])
    shifts = (tracers[:, 1]-start[:, 1]) % 1
    assert np.allclose(shifts, [.5, 0])

    report = {
        'renderer': str(args.renderer.resolve()),
        'scope': 'Finite-example independent check; not the general theorem.',
        'status': 'PASS', 'grid': [n, n],
        'cell_centers_per_endpoint_case': n*n,
        'endpoint_case_count': len(cases),
        'tracer_sample_count_per_case': len(points[::97]),
        'near_endpoint_alpha': 1-1e-10,
        'cases': cases,
        'focused_finer_support_count': len(finer_supports),
        'focused_finer_supports': finer_supports,
        'focus_tracers_initial': start.tolist(),
        'focus_tracers_final': tracers.tolist(),
        'focus_tracer_vertical_shifts_mod_1': shifts.tolist(),
    }
    args.report.write_text(json.dumps(report, indent=2)+'\n')
    print(f'PASS: {len(cases)} map/direction cases, each on {n*n:,} cell centers; '
          f'interpolation endpoint limits; {len(finer_supports)} finer supports; '
          'focus tracer displacements (1/2, 0).')
    print(f'Report: {args.report}')


if __name__ == '__main__':
    main()
