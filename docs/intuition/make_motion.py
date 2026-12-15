"""Draw every pair from one positive entry and nineteen negative entries.

Install Pillow and run python make_motion.py to write motion.gif beside this file.
"""
from itertools import combinations
from math import comb, cos, sin, tau
from functools import lru_cache
from pathlib import Path
from PIL import Image, ImageColor, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY = "#0B192B"
INK = "#F7F1DE"
MUTED = "#A4BBD0"
TEAL = "#57DECC"
GOLD = "#FFC567"
CORAL = "#FF837A"
LINE = "#30485F"
PANEL = "#152C42"


@lru_cache(None)
def font(size, bold):
    for name in (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
                 ("segoeui.ttf", "DejaVuSans.ttf")):
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    return ImageFont.load_default(size=size * S)


def label(d, x, y, value, size=21, color=INK, bold=False, anchor="mm"):
    d.text((round(S * x), round(S * y)), str(value),
           font=font(size, bold), fill=color, anchor=anchor)


def scale(*coords):
    return tuple(round(S * n) for n in coords)


def ease(u):
    u = min(1, max(0, u))
    return u * u * (3 - 2 * u)


def mix(a, b, t):
    return tuple(round(x + t * (y - x)) for x, y in
                 zip(ImageColor.getrgb(a), ImageColor.getrgb(b)))


STEPS, INTERVAL = 108, 80
M = 19
HUB = (210, 210)
RING = [(210 + 165 * sin(tau * k / M), 210 - 165 * cos(tau * k / M))
        for k in range(M)]
# Each unordered pair has a unique shorter clockwise distance on an odd ring.
CHORDS = [(i, (i + dist) % M) for dist in range(1, 10) for i in range(M)]


def check():
    entries = [-1] * M + [M]
    assert sum(entries) == 0
    assert {tuple(sorted(pair)) for pair in CHORDS} == set(combinations(range(M), 2))
    sums = [a + b for a, b in combinations(entries, 2)]
    assert sums.count(-2) == len(CHORDS) == 171
    assert sums.count(18) == comb(19, 1) == 19
    assert len(sums) == comb(20, 2) and sum(sums) == 0


def pair(d, a, b, u, color, width):
    if u <= 0:
        return
    x, y = a
    end = (x + (b[0] - x) * ease(u), y + (b[1] - y) * ease(u))
    d.line(scale(x, y, *end), fill=color, width=width)


def node(d, point, value, fill, border, text, r, size):
    x, y = point
    d.ellipse(scale(x - r, y - r, x + r, y + r),
              fill=fill, outline=border, width=2 * S)
    label(d, x, y - 1, value, size, text, True)


def frame(t):
    im = Image.new("RGB", scale(*SIZE), NAVY)
    d = ImageDraw.Draw(im)
    fade = 1 - ease((t - 95) / 12)
    red = green = 0
    for i, (a, b) in enumerate(CHORDS):
        u = (t - 6 - i / 4) / 4
        if u <= 0:
            continue
        red += int(u >= 1)
        color = mix(NAVY, "#513946" if u >= 1 else CORAL, fade)
        pair(d, RING[a], RING[b], u, color, 2 if u >= 1 else 4)
    for i, endpoint in enumerate(RING):
        u = (t - 54 - 1.6 * i) / 4
        green += int(u >= 1)
        pair(d, HUB, endpoint, u, mix(NAVY, TEAL, fade), 6)
    for p in RING:
        node(d, p, "−1", PANEL, "#CA7D7A", INK, 18, 19)
    node(d, HUB, "19", GOLD, NAVY, NAVY, 29, 27)

    d.line(scale(421, 37, 421, 382), fill=LINE, width=S)
    label(d, 456, 45, "20 numbers, zero total", 26, INK, True, "lm")
    label(d, 456, 87, "19 + 19 × (−1) = 0", 22, MUTED, False, "lm")
    for y, value, color, expression in ((152, red, CORAL, "−1 + (−1) = −2"),
                                         (217, green, TEAL, "19 + (−1) = 18")):
        d.line(scale(457, y, 481, y), fill=color, width=4 * S)
        label(d, 495, y, expression, 21, INK, False, "lm")
        label(d, 792, y - 2, value, 30, color, True, "rm")
    label(d, 456, 281, "All 190 pairs", 19, MUTED, True, "lm")
    bar = 336 / 190
    d.rounded_rectangle(scale(456, 308, 792, 326), radius=3 * S, fill=LINE)
    if red:
        d.rectangle(scale(456, 308, 456 + bar * red, 326), fill=CORAL)
    if green:
        d.rectangle(scale(456 + bar * red, 308, 456 + bar * (red + green), 326), fill=TEAL)
    if red + green == 190:
        label(d, 456, 366, "19 of 190 are nonnegative", 22, TEAL, True, "lm")
    else:
        label(d, 456, 366, f"{red + green} pairs counted", 22, INK, True, "lm")
    return im


def render():
    frames = [frame(t).resize(SIZE, Image.Resampling.LANCZOS) for t in range(STEPS)]
    # A shared palette keeps stationary parts still between frames.
    sample = Image.new("RGB", (SIZE[0], SIZE[1] * 5), NAVY)
    for i in range(5):
        sample.paste(frames[i * (STEPS - 1) // 4], (0, i * SIZE[1]))
    palette = sample.quantize(240)
    images = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    images[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=images[1:], loop=0, duration=INTERVAL, optimize=True)


if __name__ == "__main__":
    check()
    render()
