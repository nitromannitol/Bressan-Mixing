"""Replay Carbon High's octave-occupation search and test the original half-band.

The node values define a periodic bilinear field on each of twelve equal time
intervals. Every vertical trajectory displacement is bounded by the time average
of the maximum absolute vertical node velocity. If this bound plus the disk
radius is less than 1/4, the disk at height 1/4 contains only the first color.
The moving interface length and the same vertical travel give an upper bound
on the mass of short opposite-color matchings at every radius below 1/64.
"""

import math
from fractions import Fraction

import torch


def starting_pairs(size, device):
    index = torch.arange(size, device=device)
    rows, columns = torch.meshgrid(index, index, indexing="ij")
    x_index, y_index = rows.flatten(), columns.flatten()
    paired_x = x_index.clone()
    start = 0
    for level in range(int(math.log2(size)) - 1):
        count = max(1, size // (2 ** (level + 1)))
        band = (y_index >= start) & (y_index < start + count)
        paired_x[band] = x_index[band] ^ (1 << level)
        start += count
    paired_x[y_index >= start] = x_index[y_index >= start] ^ 1
    first = torch.stack([x_index, y_index], dim=-1).to(torch.float64) / size
    second = torch.stack([paired_x, y_index], dim=-1).to(torch.float64) / size
    return first, second


def interpolate(points, vx, vy):
    size = vx.shape[0]
    x, y = ((points % 1.0) * size).unbind(dim=1)
    left, bottom = torch.floor(x).long() % size, torch.floor(y).long() % size
    right, top = (left + 1) % size, (bottom + 1) % size
    a, b = x - torch.floor(x), y - torch.floor(y)
    w00, w10 = (1 - a) * (1 - b), a * (1 - b)
    w01, w11 = (1 - a) * b, a * b

    def component(values):
        return (w00 * values[left, bottom] + w10 * values[right, bottom]
                + w01 * values[left, top] + w11 * values[right, top])

    return torch.stack([component(vx), component(vy)], dim=-1)


def budget_normalized_velocity(stream):
    size = stream.shape[1]
    vx = (stream.roll(-1, 2) - stream.roll(1, 2)) * (0.5 * size)
    vy = -(stream.roll(-1, 1) - stream.roll(1, 1)) * (0.5 * size)
    dxx, dxy = (vx.roll(-1, 1) - vx) * size, (vx.roll(-1, 2) - vx) * size
    dyx, dyy = (vy.roll(-1, 1) - vy) * size, (vy.roll(-1, 2) - vy) * size
    grid_action = torch.sqrt(dxx**2 + dxy**2 + dyx**2 + dyy**2 + 1e-20).mean()
    scale = 1.0 / (grid_action + 1e-12)
    return vx * scale, vy * scale


def octave_occupation(vx, vy, first, second, epsilon):
    octaves = round(math.log2(1 / epsilon))
    occupation = first.new_zeros((octaves, len(first)))
    substeps = 4
    dt = 1 / (len(vx) * substeps)
    for horizontal, vertical in zip(vx, vy):
        for _ in range(substeps):
            v1 = interpolate(first, horizontal, vertical)
            v2 = interpolate(second, horizontal, vertical)
            speed = torch.sqrt(((v1 - v2) ** 2).sum(dim=-1) + 1e-24)
            gap = first - second
            gap = gap - torch.round(gap)
            distance = torch.sqrt((gap**2).sum(dim=-1) + 1e-24) + epsilon
            for octave in range(octaves):
                radius = (2 ** (octave + 1)) * epsilon
                active = ((distance >= radius) & (distance < 2 * radius)).to(torch.float64)
                occupation[octave] = occupation[octave] + active * speed * dt / radius
            first = (first + v1 * dt) % 1.0
            second = (second + v2 * dt) % 1.0
    return occupation


def travel_and_lipschitz_bounds(vx, vy):
    """Upper-bound vertical travel and integrated spatial Lipschitz norm."""
    size = vx.shape[1]
    vertical_maxima = vy.abs().amax(dim=(1, 2)).cpu().tolist()
    travel = sum(map(Fraction.from_float, vertical_maxima)) / len(vertical_maxima)
    jumps = torch.stack([
        (values.roll(-1, axis) - values).abs().amax(dim=(1, 2))
        for values in (vx, vy) for axis in (1, 2)
    ]).amax(dim=0).cpu()
    # Round each maximum up one binary64 value after the subtractions.
    jumps_up = torch.nextafter(jumps, torch.full_like(jumps, math.inf)).tolist()
    # Bilinear derivatives interpolate edge differences. A 2-by-2 matrix
    # whose entries are bounded by a has operator norm at most 2a.
    lipschitz = 2 * size * sum(map(Fraction.from_float, jumps_up)) / len(jumps_up)
    return travel, lipschitz


def replay(size, device):
    epsilon = 0.5 / size
    first, second = starting_pairs(size, device)
    torch.manual_seed(7)
    stream = (0.02 * torch.randn((12, size, size), dtype=torch.float64,
                                 device=device)).detach().requires_grad_(True)
    optimizer = torch.optim.Adam([stream], lr=0.03)
    maximum_score = 0.0
    maximum_travel, maximum_lipschitz = Fraction(0), Fraction(0)
    for _ in range(60):
        optimizer.zero_grad()
        vx, vy = budget_normalized_velocity(stream)
        occupation = octave_occupation(vx, vy, first, second, epsilon)
        with torch.no_grad():
            score = torch.clamp(occupation, max=1.0).sum(dim=0).mean().item()
            maximum_score = max(maximum_score, score)
            travel, lipschitz = travel_and_lipschitz_bounds(vx, vy)
            maximum_travel = max(maximum_travel, travel)
            maximum_lipschitz = max(maximum_lipschitz, lipschitz)
        (-occupation.tanh().sum(dim=0).mean()).backward()
        optimizer.step()

    travel = float(maximum_travel)
    lipschitz = float(maximum_lipschitz)
    margin = 0.25 - epsilon - travel
    # These protocols have travel below 0.1, where D*(L+log(5/(4D)))
    # is increasing in D for L >= 0. See the all-radii estimate in the audit.
    assert travel < 0.1
    matching_bound = 4 * math.log(64) / 64
    if travel:
        matching_bound += 4 * travel * (lipschitz + math.log(5 / (4 * travel)))
    print(f"N={size}  epsilon={epsilon:.9f}  best score={maximum_score:.4f}  "
          f"vertical travel bound={travel:.9f}  pure-disk margin={margin:.9f}  "
          f"integrated Lipschitz bound={lipschitz:.6f}  "
          f"all-radii matching bound={matching_bound:.6f}",
          flush=True)


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    for size in (32, 64, 128):
        replay(size, device)
