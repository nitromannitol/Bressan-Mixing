#!/usr/bin/env python3
"""Render the actual event list defining W in Section 3; no external assets."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
import io
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time

import numpy as np
from PIL import Image, ImageDraw, ImageFont
os.environ.setdefault("MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "bressan-matplotlib"))
import matplotlib
matplotlib.use("Agg")
from matplotlib import mathtext, font_manager
matplotlib.rcParams["mathtext.fontset"] = "cm"

B, J, N = 8, 2, 1024
H, TAU = F(1, B**J), F(1, 4 * B**J)
FPS, WIDTH, HEIGHT = 30, 1920, 1080
HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Event:
    kind: str
    label: F
    ell: F = F(0)
    e: F = F(0)
    role: str = ""


def events_for_w():
    events = [Event("S", (F(k) + F(1, 2)) * TAU)
              for k in range(int(1 / TAU))]
    for j in range(1, J + 1):
        ell = B**(j - 1) * H
        for k in range(1, int(1 / ell) + 1):
            e = k * ell
            t1, t2 = e + ell / 4, e + 3 * ell / 4
            events.append(Event("Q", t1, ell, e))
            if e <= 1 - 2 * ell:
                events.append(Event("E", t1, ell, e, "out"))
                events.append(Event("E", t2, ell, e, "back"))
            else:
                events.append(Event("T", t1, ell, e))
    # Python's stable sort preserves Q before E/T at equal labels.
    return sorted(events, key=lambda event: event.label)


EVENTS = events_for_w()
COARSE = F(1, B)
FOCUS_E = COARSE
FOCUS_T1, FOCUS_T2 = FOCUS_E + COARSE / 4, FOCUS_E + 3 * COARSE / 4


def initial_set():
    rows = np.arange(N)
    return np.broadcast_to((rows % int(H * N) < int(H * N / 2))[:, None],
                           (N, N)).astype(np.uint8).copy()


def endpoint(state, event, direction=1):
    """Exact raster permutation. Array row zero is the bottom of the torus."""
    result = state.copy()
    if event.kind == "S":
        cut = int(event.label * N)
        result[:, cut:] = np.roll(state[:, cut:], direction * int(B * TAU * N), axis=0)
    elif event.kind == "T":
        a, b = int((event.e - event.ell / 2) * N), int(event.e * N)
        result[:, a:b] = np.roll(state[:, a:b], direction * int(B * event.ell * N / 2), axis=0)
    elif event.kind == "E":
        a = int((event.e - event.ell / 2) * N)
        b = int((event.e + event.ell) * N)
        width = int(event.ell * N / 2)
        result[:, a:a+width], result[:, b:b+width] = state[:, b:b+width], state[:, a:a+width]
    else:
        width = int(event.ell * N)
        left = int((event.e - event.ell) * N)
        for row, bottom in enumerate(range(0, N, width)):
            # With rows increasing upward, np.rot90(k=1) is clockwise in space.
            k = 1 if row % B < B // 2 else -1
            result[bottom:bottom+width, left:left+width] = np.rot90(
                state[bottom:bottom+width, left:left+width], direction * k)
    return result


def map_points(points, event, direction=1):
    """Separate point implementation used for endpoint verification and tracers."""
    result = points.copy()
    x, y = points[:, 0], points[:, 1]
    ell, e = float(event.ell), float(event.e)
    if event.kind == "S":
        mask = x > float(event.label)
        result[mask, 1] += direction * float(B * TAU)
    elif event.kind == "T":
        mask = (x >= e - ell/2) & (x < e)
        result[mask, 1] += direction * B * ell / 2
    elif event.kind == "E":
        r = (x >= e - ell/2) & (x < e)
        p = (x >= e + ell) & (x < e + 1.5*ell)
        result[r, 0] += 1.5*ell
        result[p, 0] -= 1.5*ell
    else:
        mask = (x >= e - ell) & (x < e)
        row = np.floor(y[mask]/ell).astype(int)
        bottom = row*ell
        u, v = x[mask]-(e-ell), y[mask]-bottom
        clockwise = row % B < B // 2
        if direction == -1:
            clockwise = ~clockwise
        result[mask, 0] = e-ell + np.where(clockwise, v, ell-v)
        result[mask, 1] = bottom + np.where(clockwise, ell-u, u)
    result[:, 1] %= 1
    return result


def verify():
    state = initial_set()
    area = int(state.sum())
    counts = {kind: sum(event.kind == kind for event in EVENTS) for kind in "SQET"}
    for event in EVENTS:
        state = endpoint(state, event)
        assert int(state.sum()) == area
    target = np.broadcast_to((np.arange(N) < N//2)[:, None], (N, N))
    errors = int(np.count_nonzero(state != target))
    assert errors == 0
    for event in reversed(EVENTS):
        state = endpoint(state, event, -1)
    inverse_errors = int(np.count_nonzero(state != initial_set()))
    assert inverse_errors == 0

    # Odd coordinates on the 1/(2N) lattice avoid all map discontinuities.
    ix, iy = np.meshgrid(np.arange(1, 2*N, 16), np.arange(3, 2*N, 16))
    points = np.column_stack((ix.ravel(), iy.ravel())).astype(float)/(2*N)
    actual = points.copy()
    for event in EVENTS:
        actual = map_points(actual, event)
    predicted = points.copy()
    v_shift = np.zeros(len(points))
    for event in EVENTS:
        if event.kind == "S":
            v_shift += (points[:, 0] > float(event.label)) * float(B*TAU)
        elif event.kind == "E" and event.role == "out":
            e, ell = float(event.e), float(event.ell)
            mask = (points[:, 0] >= e+ell) & (points[:, 0] < e+1.5*ell)
            v_shift -= mask * B*ell/2
    assert np.all(v_shift/float(H) == np.rint(v_shift/float(H)))
    predicted[:, 1] = (predicted[:, 1]+v_shift) % 1
    for ell in (H, COARSE):
        for k in range(1, int(1/ell)+1):
            e = k*ell
            predicted = map_points(predicted, Event("Q", F(0), ell, e))
            predicted = map_points(predicted, Event("T", F(0), ell, e))
    point_errors = int(np.count_nonzero(np.any(actual != predicted, axis=1)))
    assert point_errors == 0
    incoming = (points[:, 1] % float(H)) < float(H/2)
    assert np.array_equal(incoming, actual[:, 1] < .5)
    shear_count = sum(event.kind == "S" and FOCUS_T1 < event.label < FOCUS_T2 for event in EVENTS)
    assert shear_count * B*TAU == B*COARSE/2
    return {
        "B": B, "J": J, "h": str(H), "tau": str(TAU), "grid": [N, N],
        "events": len(EVENTS), "event_counts": counts,
        "blue_cells_after_every_endpoint": area,
        "final_cells_differing_from_A1": errors,
        "inverse_cells_differing_from_Ah": inverse_errors,
        "factorization_point_count": len(points),
        "factorization_point_mismatches": point_errors,
        "V_preserves_Ah_on_checked_points": True,
        "focused_exchange_shear_count": shear_count,
        "focused_exchange_displacement": str(B*COARSE/2),
        "scope": "Exact checks of this finite example, not a substitute for the general proof."
    }


def shell_coordinates(u, v):
    radius = np.maximum(np.abs(u), np.abs(v))
    radius = np.maximum(radius, 1e-20)
    a, b = u/radius, v/radius
    phase = np.where(u >= np.abs(v), b+1,
             np.where(v >= np.abs(u), 3-a,
             np.where(-u >= np.abs(v), 5-b, 7+a)))
    return radius, phase


def shell_position(radius, phase):
    phase = phase % 8
    u = np.select([phase < 2, phase < 4, phase < 6], [1, 3-phase, -1], default=phase-7)
    v = np.select([phase < 2, phase < 4, phase < 6], [phase-1, 1, 5-phase], default=-1)
    return radius*u, radius*v


@lru_cache(maxsize=16)
def shell_grid(height, width):
    x, y = np.meshgrid((np.arange(width)+.5)*2/width-1,
                       (np.arange(height)+.5)*2/height-1)
    return shell_coordinates(x, y)


def warp_rows(state, left, width, row_height, amount):
    """Apply the same rectangular-shell motion separately in each row."""
    radius, phase = shell_grid(row_height, width)
    u, v = shell_position(radius, phase-amount)  # inverse sampling
    sx = np.clip(((u+1)*width/2).astype(int), 0, width-1)
    sy = np.clip(((v+1)*row_height/2).astype(int), 0, row_height-1)
    rows = state[:, left:left+width].reshape(N//row_height, row_height, width)
    return rows[:, sy, sx].reshape(N, width)


def transition(state, event, alpha, direction=1):
    if alpha >= 1:
        return endpoint(state, event, direction)
    if alpha <= 0:
        return state
    if event.kind == "E" and direction == -1:
        return transition(endpoint(state, event), event, 1-alpha, 1)
    result = state.copy()
    if event.kind in ("S", "T"):
        if event.kind == "S":
            a, b, shift = int(event.label*N), N, float(B*TAU*N)
        else:
            a, b = int((event.e-event.ell/2)*N), int(event.e*N)
            shift = float(B*event.ell*N/2)
        result[:, a:b] = np.roll(state[:, a:b], int(round(direction*alpha*shift)), axis=0)
    elif event.kind == "Q":
        width, left = int(event.ell*N), int((event.e-event.ell)*N)
        for clockwise in (True, False):
            amount = (-2 if clockwise else 2)*direction*alpha
            warped = warp_rows(state, left, width, width, amount)
            rows = np.arange(N)//width
            mask = (rows % B < B//2) == clockwise
            result[mask, left:left+width] = warped[mask]
    else:
        # Half turn of the whole rectangle, then of its three pieces.
        k = int(event.ell*N)
        left = int((event.e-event.ell/2)*N)
        if alpha < .5:
            result[:, left:left+2*k] = warp_rows(state, left, 2*k, k, 8*alpha)
        else:
            middle = state.copy()
            middle[:, left:left+2*k] = warp_rows(state, left, 2*k, k, 4)
            for start, width in ((left, k//2), (left+k//2, k), (left+3*k//2, k//2)):
                result[:, start:start+width] = warp_rows(middle, start, width, k, 4*(2*alpha-1))
    return result


def partial_points(points, event, alpha, direction=1):
    if alpha >= 1:
        return map_points(points, event, direction)
    if event.kind == "E" and direction == -1:
        return partial_points(map_points(points, event), event, 1-alpha, 1)
    result = points.copy()
    ell, e = float(event.ell), float(event.e)
    if event.kind in ("S", "T"):
        mask = ((points[:, 0] > float(event.label)) if event.kind == "S" else
                ((points[:, 0] >= e-ell/2) & (points[:, 0] < e)))
        shift = float(B*TAU) if event.kind == "S" else B*ell/2
        result[mask, 1] = (points[mask, 1]+direction*alpha*shift) % 1
        return result

    def turn(source, left, width, height, amount):
        target = source.copy()
        mask = (source[:, 0] >= left) & (source[:, 0] < left+width)
        row = np.floor(source[mask, 1]/height)
        cx, cy = left+width/2, (row+.5)*height
        r, s = shell_coordinates((source[mask, 0]-cx)*2/width,
                                (source[mask, 1]-cy)*2/height)
        u, v = shell_position(r, s+amount)
        target[mask, 0], target[mask, 1] = cx+u*width/2, cy+v*height/2
        return target

    if event.kind == "Q":
        row = np.floor(points[:, 1]/ell).astype(int)
        for clockwise in (True, False):
            candidate = turn(points, e-ell, ell, ell, (-2 if clockwise else 2)*direction*alpha)
            mask = (row % B < B//2) == clockwise
            result[mask] = candidate[mask]
    else:
        left = e-ell/2
        result = turn(points, left, 2*ell, ell, min(4, 8*alpha))
        if alpha >= .5:
            for start, width in ((left, ell/2), (e, ell), (e+ell, ell/2)):
                result = turn(result, start, width, ell, 4*(2*alpha-1))
    return result


@dataclass
class Segment:
    frames: int
    chapter: int
    event_index: int | None = None
    direction: int = 1


def make_timeline():
    chapters, segments = [], []
    frame = 0

    def chapter(key, title, summary):
        chapters.append(dict(key=key, title=title, summary=summary,
                             start_frame=frame, start=frame/FPS))

    def add(frames, index=None, direction=1):
        nonlocal frame
        segments.append(Segment(frames, len(chapters)-1, index, direction))
        frame += frames

    chapter("intro", "W gathers fine stripes into one half",
            "The example uses B=8 and J=2: the two column widths are 1/64 and 1/8.")
    add(12*FPS)
    chapter("sweep", "Begin the ordered sweep",
            "Apply every map in increasing label order. A shear's label is also the x-position of its left edge.")
    lifted, continued, boundary = False, False, False
    for index, event in enumerate(EVENTS):
        focused = event.ell == COARSE and event.e == FOCUS_E
        if focused and event.kind == "Q":
            chapter("turn", "Turn the first coarse column",
                    "The directions align the half-squares. The right half of this column will next be exchanged.")
        elif focused and event.kind == "E" and event.role == "out":
            chapter("exchange", "Move the right half ahead of the shears",
                    "E_I exchanges R_I with P_I. The circle and square mark material initially in these two strips.")
        elif event.label > FOCUS_T1 and event.label < FOCUS_T2 and not lifted:
            lifted = True
            chapter("lift", "Sixteen shared shears supply the lift",
                    "The circle waits in P_I and rises by 1/2. Intervening finer maps are supported between the two strips.")
        elif focused and event.kind == "E" and event.role == "back":
            chapter("return", "Return the lifted material",
                    "The second E_I brings the circle back to R_I, higher by Delta=1/2. The square returns at its initial height.")
        elif event.label > FOCUS_T2 and not continued:
            continued = True
            chapter("continue", "Continue the same sweep at both widths",
                    "All quarter turns, exchanges, and shears are shown in the actual order defining W.")
        if event.kind == "Q" and event.ell == COARSE and event.e == 1-COARSE and not boundary:
            boundary = True
            chapter("boundary", "Use direct translations at the right edge",
                    "At each width, the last two columns use a direct translation instead of an exchange.")
        frames = {"S": 2, "Q": 3, "E": 4, "T": 18}[event.kind]
        if event.ell == COARSE:
            frames = {"Q": 24, "E": 30, "T": 30}[event.kind]
        if FOCUS_T1 < event.label < FOCUS_T2:
            frames = {"S": 8, "Q": 10, "E": 12, "T": 20}[event.kind]
        if focused:
            frames = (6 if event.role == "back" else 8)*FPS
        add(frames, index)
    chapter("result", "The forward map has sorted the stripes",
            "W(A_h)=A_1: all the blue fluid lies in the lower half. The mixing direction is the inverse.")
    add(8*FPS)
    chapter("reverse", "Reverse W to mix the lower half",
            "Apply inverse maps in reverse order. In this faster run, the blue lower half returns to fine stripes.")
    for index in reversed(range(len(EVENTS))):
        event = EVENTS[index]
        add(10 if event.ell == COARSE else 1, index, -1)
    chapter("end", "The fine stripes are recovered",
            "W inverse(A_1)=A_h. The blue fluid again occupies the lower half of each of 64 stripe periods.")
    add(6*FPS)
    for index, item in enumerate(chapters):
        stop = chapters[index+1]["start_frame"] if index+1 < len(chapters) else frame
        item["end_frame"], item["end"] = stop, stop/FPS
    return chapters, segments, frame


INK = (35, 43, 49)
MUTED = (92, 104, 114)
BLUE = (95, 146, 183)
AMBER = (185, 112, 53)
PAPER = (247, 247, 243)
FLUID_WHITE = (255, 255, 252)
LINE = (213, 219, 221)
PALETTE = np.array([FLUID_WHITE, BLUE], dtype=np.uint8)
BOX_X, BOX_Y, BOX_SIZE = 92, 164, 832
CARD_X, CARD_Y = 988, 178


@lru_cache(maxsize=32)
def font(size, bold=False):
    path = Path(matplotlib.get_data_path()) / "fonts" / "ttf" / (
        "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf")
    return ImageFont.truetype(str(path), size)


@lru_cache(maxsize=128)
def math_image(expression, size=29):
    buf = io.BytesIO()
    color = "#%02x%02x%02x" % INK
    mathtext.math_to_image("$"+expression+"$", buf, dpi=110,
                          prop=font_manager.FontProperties(size=size), color=color, format="png")
    buf.seek(0)
    return Image.open(buf).convert("RGBA")


def formula(canvas, expression, xy, size=29, max_width=780):
    image = math_image(expression, size)
    if image.width > max_width:
        image = image.resize((max_width, round(image.height*max_width/image.width)), Image.Resampling.LANCZOS)
    canvas.paste(image, xy, image)
    return image.height


def text_lines(draw, text, xy, size=30, width=770, color=INK, bold=False, leading=1.4):
    words, lines, line = text.split(), [], ""
    face = font(size, bold)
    for word in words:
        candidate = line+" "+word if line else word
        if line and draw.textlength(candidate, font=face) > width:
            lines.append(line)
            line = word
        else:
            line = candidate
    if line:
        lines.append(line)
    x, y = xy
    for line in lines:
        draw.text((x, y), line, font=face, fill=color)
        y += round(size*leading)
    return y


def arrow(draw, start, end, color=AMBER, width=5, head=13):
    draw.line((start, end), fill=color, width=width)
    angle = math.atan2(end[1]-start[1], end[0]-start[0])
    side1 = (end[0]-head*math.cos(angle-.5), end[1]-head*math.sin(angle-.5))
    side2 = (end[0]-head*math.cos(angle+.5), end[1]-head*math.sin(angle+.5))
    draw.polygon((end, side1, side2), fill=color)


def dashed(draw, start, end, fill, width=2, dash=9):
    start, end = np.array(start, float), np.array(end, float)
    length = np.linalg.norm(end-start)
    if length == 0:
        return
    unit = (end-start)/length
    for distance in np.arange(0, length, 2*dash):
        a, b = start+unit*distance, start+unit*min(length, distance+dash)
        draw.line((tuple(a), tuple(b)), fill=fill, width=width)


def screen_point(x, y):
    return BOX_X+x*BOX_SIZE, BOX_Y+(1-y)*BOX_SIZE


def strip_outline(draw, left, right, color, width=4, is_dashed=False):
    x1, x2 = BOX_X+left*BOX_SIZE, BOX_X+right*BOX_SIZE
    if is_dashed:
        for x in (x1, x2):
            dashed(draw, (x, BOX_Y), (x, BOX_Y+BOX_SIZE), color, width)
    else:
        draw.rectangle((x1, BOX_Y, x2, BOX_Y+BOX_SIZE), outline=color, width=width)


def paint(state, chapter, event=None, alpha=1, direction=1, event_index=0,
          tracers=None, shear_count=0, total_chapters=11):
    canvas = Image.new("RGB", (WIDTH, HEIGHT), PAPER)
    draw = ImageDraw.Draw(canvas)
    draw.text((72, 37), "The map W: one sweep, two widths", font=font(48, True), fill=INK)
    draw.text((74, 105), chapter["title"], font=font(31), fill=MUTED)
    draw.text((1620, 51), "B = 8   ·   J = 2", font=font(25), fill=MUTED)
    picture = Image.fromarray(PALETTE[np.flipud(state)])
    picture = picture.resize((BOX_SIZE, BOX_SIZE), Image.Resampling.LANCZOS)
    canvas.paste(picture, (BOX_X, BOX_Y))
    draw.rectangle((BOX_X, BOX_Y, BOX_X+BOX_SIZE, BOX_Y+BOX_SIZE), outline=INK, width=3)
    for k in range(1, B):
        x = BOX_X+k*BOX_SIZE/B
        draw.line((x, BOX_Y, x, BOX_Y+BOX_SIZE), fill=(180, 194, 200), width=1)
    draw.text((BOX_X-33, BOX_Y-14), "1", font=font(23), fill=MUTED)
    draw.text((BOX_X-33, BOX_Y+BOX_SIZE-18), "0", font=font(23), fill=MUTED)
    draw.text((BOX_X-39, BOX_Y+BOX_SIZE/2-15), "y", font=font(23), fill=MUTED)
    draw.text((BOX_X-3, BOX_Y+BOX_SIZE+10), "0", font=font(23), fill=MUTED)
    draw.text((BOX_X+BOX_SIZE-12, BOX_Y+BOX_SIZE+10), "1", font=font(23), fill=MUTED)
    draw.text((BOX_X+BOX_SIZE/2-6, BOX_Y+BOX_SIZE+10), "x", font=font(23), fill=MUTED)

    focus = chapter["key"] in ("exchange", "lift", "return")
    if focus:
        ell, e = float(COARSE), float(FOCUS_E)
        strip_outline(draw, e-ell/2, e, (20, 66, 101), is_dashed=True)
        strip_outline(draw, e+ell, e+1.5*ell, AMBER, is_dashed=True)

    if event:
        ell, e = float(event.ell), float(event.e)
        if event.kind == "S":
            threshold = float(event.label)
            x = BOX_X+threshold*BOX_SIZE
            draw.line((x, BOX_Y, x, BOX_Y+BOX_SIZE), fill=AMBER, width=4)
            for xp in np.linspace(threshold+.06, .94, max(1, int((1-threshold)*6))):
                if xp < threshold or xp > .98:
                    continue
                base = screen_point(xp, .48)
                tip = screen_point(xp, .58 if direction == 1 else .38)
                arrow(draw, base, tip, width=4)
        elif event.kind == "Q":
            strip_outline(draw, e-ell, e, AMBER)
        elif event.kind == "E":
            strip_outline(draw, e-ell/2, e, (20, 66, 101))
            strip_outline(draw, e+ell, e+1.5*ell, AMBER)
            if event.ell == COARSE:
                x1, x2 = BOX_X+(e-ell/4)*BOX_SIZE, BOX_X+(e+1.25*ell)*BOX_SIZE
                arrow(draw, (x1, BOX_Y-10), (x2, BOX_Y-10), width=3, head=10)
                arrow(draw, (x2, BOX_Y-10), (x1, BOX_Y-10), width=3, head=10)
        else:
            strip_outline(draw, e-ell/2, e, AMBER)
            base = screen_point(e-ell/4, .4)
            arrow(draw, base, screen_point(e-ell/4, .55 if direction == 1 else .25))

    if tracers is not None:
        cx, cy = screen_point(*tracers[0])
        draw.ellipse((cx-10, cy-10, cx+10, cy+10), fill=(20, 66, 101), outline="white", width=4)
        sx, sy = screen_point(*tracers[1])
        draw.rectangle((sx-9, sy-9, sx+9, sy+9), fill=AMBER, outline="white", width=4)

    draw.rounded_rectangle((CARD_X-20, CARD_Y, 1852, 860), radius=18,
                           fill=(255, 255, 253), outline=LINE, width=2)
    x, y = CARD_X+10, CARD_Y+25
    key = chapter["key"]
    if key == "intro":
        text_lines(draw, "A small example with two widths", (x, y), 35, bold=True)
        formula(canvas, r"B=8,\quad J=2,\quad h=B^{-J}=\frac{1}{64}", (x, y+74), 29)
        text_lines(draw, "B is the refinement factor; J is the number of widths.", (x, y+147), 28)
        formula(canvas, r"\ell\in\left\{\frac{1}{64},\frac{1}{8}\right\},\qquad \tau=\frac{h}{4}=\frac{1}{256}", (x, y+250), 30)
        text_lines(draw, "ℓ is a column width. τ is the spacing of the shear labels.", (x, y+331), 28)
        formula(canvas, r"\mathrm{blue}=A_h\ \overset{W}{\longrightarrow}\ A_1", (x, y+447), 35)
        text_lines(draw, "Each h-period has its lower half blue. The target is the lower half of the square.", (x, y+525), 29)
    elif key in ("result", "end"):
        title = "All blue is in the lower half" if key == "result" else "64 stripe periods, again"
        text_lines(draw, title, (x, y), 36, bold=True)
        expression = r"W(A_h)=A_1" if key == "result" else r"W^{-1}(A_1)=A_h"
        formula(canvas, expression, (x, y+90), 46)
        desc = ("The forward composition sorts the fine stripes. Its inverse is the mixing map."
                if key == "result" else "The lower half has been mixed into fine horizontal stripes of period h = 1/64.")
        text_lines(draw, desc, (x, y+204), 32)
        if key == "result":
            text_lines(draw, "Now run the construction backward.", (x, y+370), 32, bold=True)
            formula(canvas, r"A_1\ \overset{W^{-1}}{\longrightarrow}\ A_h", (x, y+435), 35)
        else:
            text_lines(draw, "One shear family served both widths.", (x, y+370), 32, bold=True)
            formula(canvas, r"\ell=\frac{1}{64}\quad\mathrm{and}\quad\ell=\frac{1}{8}", (x, y+435), 32)
        text_lines(draw, "Every completed map preserves the area of each fluid.",
                   (x, y+550), 28, color=MUTED)
    else:
        names = {"S": "Shared vertical shear", "Q": "Quarter turns in one column",
                 "E": "Exchange two strips", "T": "Direct boundary translation"}
        stable_titles = {"sweep": "One ordered family of maps",
                         "lift": "Sixteen shears supply the lift",
                         "continue": "The same shears serve both widths",
                         "boundary": "Finish the boundary columns",
                         "reverse": "Inverse maps, reverse order"}
        stable = key in stable_titles
        text_lines(draw, stable_titles.get(key, names[event.kind]), (x, y), 35, bold=True)
        inv = "^{-1}" if direction == -1 else ""
        expressions = {"S": r"S_t"+inv+r":\quad y\mapsto y"+("-" if direction == -1 else "+")+r"B\tau=y"+("-" if direction == -1 else "+")+r"\frac{1}{32}",
                       "Q": r"Q_I"+inv+r",\qquad \ell="+str(event.ell),
                       "E": r"E_I:\quad R_I\longleftrightarrow P_I",
                       "T": r"T_{R_I}"+r"("+("-" if direction == -1 else "")+r"\Delta),\qquad \Delta=\frac{B\ell}{2}"}
        stable_formulas = {"sweep": r"S_t:\quad y\mapsto y+B\tau=y+\frac{1}{32}",
                           "lift": r"16\times\frac{1}{32}=\Delta=\frac{1}{2}",
                           "continue": r"\ell=\frac{1}{64}\quad\mathrm{and}\quad\ell=\frac{1}{8}",
                           "boundary": r"T_{R_I}(\Delta),\qquad\Delta=\frac{B\ell}{2}",
                           "reverse": r"W^{-1}:\quad A_1\longrightarrow A_h"}
        formula(canvas, stable_formulas.get(key, expressions[event.kind]), (x, y+77), 34)
        explanations = {
            "S": "The shear label t is also its x-position. Every point to the right moves vertically; the left side stays fixed.",
            "Q": ("In column I, each group of eight squares turns clockwise in the lower four and counterclockwise in the upper four."
                  if direction == 1 else "Undo the turns in column I: lower four counterclockwise, upper four clockwise, in each group of eight."),
            "E": "Exchange the contents of the two equally wide strips.",
            "T": "For each width, the last two columns slide their right halves directly. No exchange is needed."
        }
        stable_explanations = {
            "sweep": "A shear's label t is also its x-position. It moves every point to the right upward. The other maps act in columns and strips.",
            "lift": "Between the two exchanges, sixteen shears pass. Each lifts the circle by 1/32; the square stays on the fixed side.",
            "continue": "Turn a column, exchange its right half, let the shared shears lift it, and return it. Smaller maps occur between larger exchanges.",
            "boundary": "At each width, the last two columns slide their right halves directly. Their labels can extend slightly beyond 1.",
            "reverse": "Undo every map, starting with the last. Shears move downward, quarter turns change direction, and each exchange is undone."
        }
        if stable:
            text_lines(draw, stable_explanations[key], (x, y+170), 29)
        elif event.kind == "E":
            draw.text((x, y+170), "Right half of the column:", font=font(29), fill=INK)
            formula(canvas, r"R_I", (x+365, y+169), 26)
            draw.text((x, y+220), "Strip to its right:", font=font(29), fill=INK)
            formula(canvas, r"P_I", (x+255, y+219), 26)
            text_lines(draw, explanations["E"], (x, y+270), 27)
        else:
            text_lines(draw, explanations[event.kind], (x, y+170), 29)
        draw.line((x, y+335, 1812, y+335), fill=LINE, width=2)
        if focus:
            text_lines(draw, "Follow the circle and square", (x, y+365), 30, bold=True)
            draw.ellipse((x+2, y+424, x+21, y+443), fill=(20, 66, 101))
            draw.text((x+36, y+416), "starts in", font=font(26), fill=INK)
            formula(canvas, r"R_I", (x+156, y+415), 25)
            draw.rectangle((x+354, y+424, x+373, y+443), fill=AMBER)
            draw.text((x+390, y+416), "starts in", font=font(26), fill=INK)
            formula(canvas, r"P_I", (x+510, y+415), 25)
            count = shear_count
            if event.kind == "S" and FOCUS_T1 < event.label < FOCUS_T2:
                count += alpha
            lift = min(16, count)/32
            draw.text((x, y+485), f"Lift collected from the shears: {lift:.3f}", font=font(29), fill=INK)
            if key == "lift":
                text_lines(draw, "Finer maps stay between the two strips.", (x, y+543), 27, color=MUTED)
            else:
                text_lines(draw, "The required lift is Δ = Bℓ/2 = 1/2.", (x, y+543), 27, color=MUTED)
        elif key == "sweep":
            formula(canvas, r"Q_I", (x, y+365), 27)
            text_lines(draw, "Quarter turns in one column I.", (x+95, y+367), 28, width=680)
            formula(canvas, r"E_I", (x, y+430), 27)
            text_lines(draw, "Exchange two equal-width strips.", (x+95, y+432), 28, width=680)
            text_lines(draw, "Apply maps in increasing label order.", (x, y+532), 27, color=MUTED)
        else:
            text_lines(draw, chapter["summary"], (x, y+365), 30)
            if event.ell:
                draw.text((x, y+532), f"Column width ℓ = {event.ell}", font=font(29), fill=MUTED)
            else:
                draw.text((x, y+532), "One shear family serves both widths.", font=font(27), fill=MUTED)
        draw.text((x, y+610), "Now: "+names[event.kind].lower(), font=font(23), fill=MUTED)

    timeline_x, timeline_y, timeline_w = CARD_X, 944, 824
    label = float(event.label) if event else (float(EVENTS[-1].label) if key == "result" else 0.)
    text = f"Label {label:.5f}   ·   map {event_index+1} / {len(EVENTS)}" if event else "Ordering labels, not physical time"
    draw.text((timeline_x, 893), text, font=font(25), fill=MUTED)
    maximum = float(EVENTS[-1].label)
    draw.line((timeline_x, timeline_y, timeline_x+timeline_w, timeline_y), fill=LINE, width=4)
    for item in EVENTS:
        xp = timeline_x+float(item.label)/maximum*timeline_w
        if item.kind == "Q":
            draw.line((xp, timeline_y-9, xp, timeline_y+9), fill=AMBER if item.ell == COARSE else MUTED, width=2)
    cursor = timeline_x+min(label, maximum)/maximum*timeline_w
    draw.line((cursor, timeline_y-17, cursor, timeline_y+17), fill=INK, width=4)
    draw.text((timeline_x, 969), "0", font=font(22), fill=MUTED)
    draw.text((timeline_x+timeline_w-64, 969), "33/32", font=font(22), fill=MUTED)
    draw.text((timeline_x+165, 1007), "Opposite sides of the square are identified.", font=font(22), fill=MUTED)
    draw.text((74, 1050), "Exact discrete map endpoints  ·  illustrative transitions  ·  the smooth approximation is not shown",
              font=font(22), fill=MUTED)
    return canvas


def write_player(output, chapters):
    data = json.dumps(chapters, ensure_ascii=False).replace("<", "\\u003c")
    html = '''<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>The map W — a mathematical animation</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f5f1;color:#232b31;font:17px/1.55 system-ui,sans-serif}
main{max-width:1500px;margin:30px auto;padding:0 24px}h1{font-size:30px;margin:0 0 6px}p{margin:4px 0 18px}
.layout{display:grid;grid-template-columns:minmax(0,1fr) 310px;gap:24px}.screen{background:#fff;border:1px solid #d5dbdd;border-radius:10px;overflow:hidden}
video{display:block;width:100%;max-height:80vh;background:#f7f7f3}.controls{display:flex;flex-wrap:wrap;align-items:center;gap:12px;padding:12px}
button,select{font:inherit;border:1px solid #b7c1c7;border-radius:6px;padding:6px 11px;background:white;color:#232b31;cursor:pointer}
button:hover,button:focus-visible{background:#e3edf3}aside ol{list-style:none;padding:0;margin:0;display:grid;gap:8px}
.chapter{width:100%;text-align:left;display:flex;gap:10px;font-size:15px}.chapter span:first-child{font-variant-numeric:tabular-nums;color:#59656e}
.chapter.active{background:#dce9f2;border-color:#5f92b7}.summary{padding:0 16px 16px;min-height:80px;font-size:16px}
.fine{font-size:14px;color:#5c6872}label{font-size:14px}.screen:fullscreen{display:flex;flex-direction:column;justify-content:center;background:#f7f7f3}
.screen:fullscreen video{max-height:88vh}.screen:fullscreen .summary{display:none}
@media(max-width:1050px){.layout{grid-template-columns:1fr}aside ol{grid-template-columns:repeat(2,minmax(0,1fr))}}
</style>
<main><h1>The map W: one sweep, two widths</h1>
<p>The example uses B = 8 and J = 2. Forward W gathers fine stripes into the lower half; reversing W mixes it.</p>
<div class="layout"><section class="screen" id="screen">
<video id="video" controls playsinline preload="metadata" poster="poster.png"><source src="w-animation.mp4" type="video/mp4"></video>
<div class="controls"><button id="previous">Previous chapter</button><button id="next">Next chapter</button>
<select id="speed" aria-label="Playback speed"><option value="0.5">0.5×</option><option value="0.85" selected>0.85×</option><option value="1">1×</option><option value="1.5">1.5×</option><option value="2">2×</option></select>
<label><input id="pause" type="checkbox"> Pause between chapters</label><button id="full">Enlarge</button></div>
<div class="summary" id="summary"></div></section><aside aria-label="Chapters"><ol id="chapters"></ol></aside></div>
<p class="fine">Space: play/pause · Left/right: previous/next chapter. Exact discrete map endpoints; illustrative transitions. This is not the smooth approximation from Section 4.</p>
<p class="fine"><a href="w-animation.mp4" download>Download the video</a> · <a href="chapters.json">Chapter times</a> · <a href="verification.json">Checks of this example</a></p>
</main><script>
const chapters=CHAPTER_DATA;
const video=document.querySelector('#video'),list=document.querySelector('#chapters'),summary=document.querySelector('#summary');
let active=0,lastTime=0,ignorePause=false;
const clock=s=>Math.floor(s/60)+':'+String(Math.floor(s%60)).padStart(2,'0');
chapters.forEach((c,i)=>{const li=document.createElement('li'),button=document.createElement('button');button.className='chapter';button.innerHTML='<span>'+clock(c.start)+'</span><span></span>';button.lastChild.textContent=c.title;button.onclick=()=>jump(i);li.append(button);list.append(li)});
function indexAt(time){let n=0;chapters.forEach((c,i)=>{if(time>=c.start-.01)n=i});return n}
function refresh(){active=indexAt(video.currentTime);[...list.querySelectorAll('button')].forEach((b,i)=>b.classList.toggle('active',i===active));summary.textContent=chapters[active].summary}
function jump(i){i=Math.max(0,Math.min(chapters.length-1,i));ignorePause=true;video.currentTime=chapters[i].start;lastTime=video.currentTime;refresh()}
document.querySelector('#previous').onclick=()=>jump(active-1);document.querySelector('#next').onclick=()=>jump(active+1);
document.querySelector('#speed').onchange=e=>video.playbackRate=Number(e.target.value);video.playbackRate=.85;
document.querySelector('#full').onclick=()=>{const s=document.querySelector('#screen');if(document.fullscreenElement)document.exitFullscreen();else s.requestFullscreen()};
video.addEventListener('seeked',()=>{lastTime=video.currentTime;ignorePause=false;refresh()});
video.addEventListener('timeupdate',()=>{const now=video.currentTime;if(document.querySelector('#pause').checked&&!ignorePause&&!video.paused&&now>=lastTime){const crossed=chapters.find((c,i)=>i>0&&c.start>lastTime&&c.start<=now);if(crossed)video.pause()}lastTime=now;refresh()});
document.addEventListener('keydown',e=>{if(['INPUT','SELECT','BUTTON'].includes(document.activeElement.tagName))return;if(e.code==='Space'){e.preventDefault();video.paused?video.play():video.pause()}if(e.code==='ArrowLeft'){e.preventDefault();jump(active-1)}if(e.code==='ArrowRight'){e.preventDefault();jump(active+1)}});refresh();
</script></html>'''
    (output/"index.html").write_text(html.replace("CHAPTER_DATA", data))


def render(output, review_dir, frames_only=False):
    chapters, segments, total_frames = make_timeline()
    output.mkdir(parents=True, exist_ok=True)
    review_dir.mkdir(parents=True, exist_ok=True)
    (output/"chapters.json").write_text(json.dumps(chapters, indent=2, ensure_ascii=False)+"\n")
    write_player(output, chapters)
    state = initial_set()
    focus_points, shear_count = None, 0
    last_chapter, frame_number = -1, 0
    elapsed = time.monotonic()
    encoder, error_log = None, None
    if not frames_only:
        error_log = (review_dir/"ffmpeg.log").open("wb")
        encoder = subprocess.Popen([
            "ffmpeg", "-y", "-loglevel", "warning", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-pix_fmt", "rgb24", "-s", f"{WIDTH}x{HEIGHT}", "-r", str(FPS), "-i", "-", "-an",
            "-c:v", "libx264", "-preset", "veryfast", "-crf", "19", "-threads", "4",
            "-pix_fmt", "yuv420p", "-movflags", "+faststart", str(output/"w-animation.mp4")
        ], stdin=subprocess.PIPE, stderr=error_log)
    try:
        for segment in segments:
            chapter = chapters[segment.chapter]
            event = EVENTS[segment.event_index] if segment.event_index is not None else None
            new_chapter = segment.chapter != last_chapter
            if new_chapter:
                print(f"{frame_number/FPS:6.1f}s  {chapter['title']}", flush=True)
            if event and event.kind == "E" and event.ell == COARSE and event.e == FOCUS_E and event.role == "out" and segment.direction == 1:
                focus_points = np.array([[float(FOCUS_E-COARSE/4), .2],
                                         [float(FOCUS_E+5*COARSE/4), .2]])
            in_focus = chapter["key"] in ("exchange", "lift", "return")
            sample_indices = {0, segment.frames//2, segment.frames-1} if new_chapter else set()
            # Review the final collected lift as well as every chapter opening.
            if event and event.label == FOCUS_T2 and event.ell == COARSE:
                sample_indices.add(segment.frames-1)
            indices = sorted(sample_indices) if frames_only else range(segment.frames)
            for local_frame in indices:
                alpha = min(1, (local_frame+1)/max(1, segment.frames*.8))
                displayed = transition(state, event, alpha, segment.direction) if event else state
                markers = (partial_points(focus_points, event, alpha, segment.direction)
                           if event and focus_points is not None and in_focus else None)
                canvas = paint(displayed, chapter, event, alpha, segment.direction,
                               segment.event_index or 0, markers, shear_count, len(chapters))
                if new_chapter and local_frame == 0:
                    canvas.save(review_dir/f"{segment.chapter+1:02d}-{chapter['key']}.png")
                    if chapter["key"] == "intro":
                        canvas.save(output/"poster.png")
                if local_frame in sample_indices:
                    canvas.save(review_dir/f"{segment.chapter+1:02d}-{chapter['key']}-{local_frame:03d}.png")
                if encoder:
                    encoder.stdin.write(canvas.tobytes())
            if event:
                state = endpoint(state, event, segment.direction)
                if focus_points is not None and in_focus:
                    focus_points = map_points(focus_points, event, segment.direction)
                if event.kind == "S" and FOCUS_T1 < event.label < FOCUS_T2 and segment.direction == 1:
                    shear_count += 1
            last_chapter = segment.chapter
            frame_number += segment.frames
        assert np.array_equal(state, initial_set())
    finally:
        if encoder:
            encoder.stdin.close()
            code = encoder.wait()
            error_log.close()
            if code:
                raise RuntimeError(f"ffmpeg failed with status {code}; see {review_dir/'ffmpeg.log'}")
    print(f"{total_frames} frames, {total_frames/FPS:.2f} seconds; completed in {time.monotonic()-elapsed:.1f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE)
    parser.add_argument("--review-dir", type=Path, default=Path(tempfile.gettempdir())/"bressan-w-review")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--frames-only", action="store_true")
    args = parser.parse_args()
    report = verify()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/"verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report), flush=True)
    if not args.verify_only:
        render(args.output, args.review_dir, args.frames_only)


if __name__ == "__main__":
    main()
