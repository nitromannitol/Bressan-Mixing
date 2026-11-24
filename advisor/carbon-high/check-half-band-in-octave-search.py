"""Replay Carbon High's octave-occupation search and test the original half-band.

The node values define a periodic bilinear field on each of twelve equal time
intervals. Every vertical trajectory displacement is bounded by the time average
of the maximum absolute vertical node velocity. If this bound plus the disk
radius is less than 1/4, the disk at height 1/4 contains only the first color.
"""

import math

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


def replay(size, device):
    epsilon = 0.5 / size
    first, second = starting_pairs(size, device)
    torch.manual_seed(7)
    stream = (0.02 * torch.randn((12, size, size), dtype=torch.float64,
                                 device=device)).detach().requires_grad_(True)
    optimizer = torch.optim.Adam([stream], lr=0.03)
    maximum_score, maximum_travel = 0.0, 0.0
    for _ in range(60):
        optimizer.zero_grad()
        vx, vy = budget_normalized_velocity(stream)
        occupation = octave_occupation(vx, vy, first, second, epsilon)
        with torch.no_grad():
            score = torch.clamp(occupation, max=1.0).sum(dim=0).mean().item()
            maximum_score = max(maximum_score, score)
            travel = vy.abs().amax(dim=(1, 2)).mean().item()
            maximum_travel = max(maximum_travel, travel)
        (-occupation.tanh().sum(dim=0).mean()).backward()
        optimizer.step()

    margin = 0.25 - epsilon - maximum_travel
    print(f"N={size}  epsilon={epsilon:.9f}  best score={maximum_score:.4f}  "
          f"vertical travel bound={maximum_travel:.9f}  pure-disk margin={margin:.9f}",
          flush=True)


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    for size in (32, 64, 128):
        replay(size, device)
