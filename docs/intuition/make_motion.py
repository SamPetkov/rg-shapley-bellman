"""An input box and the exact range of a single ReLU neuron.

Run python make_motion.py with Python 3 and Pillow installed.
The animation is saved beside this script.
"""

from functools import lru_cache
import math
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY = "#0B192B"
WHITE, MUTED = "#F5F1E8", "#ACC1D3"
TEAL, GOLD, CORAL = "#42DFCD", "#FFC85C", "#FF8978"
GRID, GUIDE = "#213950", "#526E86"


@lru_cache(maxsize=None)
def font(size, face):
    options = {
        "text": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    windows, portable = options[face]
    for name in (Path("C:/Windows/Fonts") / windows, portable,
                 Path("/usr/share/fonts/truetype/dejavu") / portable):
        try:
            return ImageFont.truetype(str(name), S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


def palette():
    # Keep the same shades on every frame, including antialiased edges.
    colors = [NAVY, GRID, GUIDE, MUTED, WHITE, GOLD, TEAL, CORAL,
              "#123F4C", "#3A2C39", "#2B455A", "#604352", "#26717C"]
    rgb = [bytes.fromhex(color[1:]) for color in colors]
    shades = list(rgb)
    for color in rgb[1:]:
        shades.extend(bytes(round(a + (b-a)*t/16) for a, b in zip(rgb[0], color))
                      for t in range(1, 16))
    result = Image.new("P", (1, 1))
    result.putpalette(b"".join(shades))
    return result


PALETTE = palette()


class Canvas:
    def __init__(self):
        self.image = Image.new("RGB", (W * S, H * S), NAVY)
        self.draw = ImageDraw.Draw(self.image)

    def label(self, x, y, value, size=18, color=WHITE, face="text", anchor="lm"):
        self.draw.text((S*x, S*y), value, font=font(size, face),
                       anchor=anchor, fill=color)

    def line(self, points, color=GRID, width=1):
        self.draw.line([(S*x, S*y) for x, y in points], fill=color,
                       width=round(S*width), joint="curve")

    def box(self, x, y, u, v, color):
        self.draw.rectangle((S*x, S*y, S*u, S*v), fill=color)

    def dot(self, x, y, radius, color):
        self.draw.ellipse((S*(x-radius), S*(y-radius), S*(x+radius),
                           S*(y+radius)), fill=color)

    def finish(self):
        image = self.image.resize((W, H), Image.Resampling.LANCZOS)
        return image.quantize(palette=PALETTE, dither=Image.Dither.NONE)


COUNT = 84


def frame(i):
    c = Canvas()
    radius = round(0.56 + 0.44 * math.sin(math.tau * i / COUNT), 2)
    lo, hi = 0.5 - 2*radius, 0.5 + 2*radius
    corners = [0.5 + x - y for x in (1-radius, 1+radius)
               for y in (1-radius, 1+radius)]
    assert math.isclose(min(corners), lo, abs_tol=1e-12)
    assert math.isclose(max(corners), hi, abs_tol=1e-12)

    c.label(32, 36, "One neuron, two uncertain inputs", 26, WHITE, "bold")
    c.label(807, 38, f"r = {radius:.2f}", 22, TEAL, "mono", "rm")
    c.line([(32, 68), (808, 68)])
    c.label(32, 93, "Each input lies within r of 1", 18, WHITE, "bold")

    # The horizontal coordinate is x and the vertical coordinate is y.
    cx, cy, unit = 178, 251, 115
    d = unit * radius
    c.box(cx-d, cy-d, cx+d, cy+d, "#123F4C")
    for j in range(-2, 3):
        q = unit * j / 2
        c.line([(cx+q, cy-unit), (cx+q, cy+unit)], GRID if j else GUIDE)
        c.line([(cx-unit, cy+q), (cx+unit, cy+q)], GRID if j else GUIDE)
        if j % 2 == 0:
            c.label(cx+q, 386, str(1+j//2), 16, MUTED, "mono", "mm")
            c.label(44, cy-q, str(1+j//2), 16, MUTED, "mono", "mm")
    c.label(319, 366, "x", 19, WHITE, "bold", "mm")
    c.label(63, 116, "y", 18, WHITE, "bold", "mm")
    c.line([(cx-d, cy-d), (cx+d, cy-d), (cx+d, cy+d),
            (cx-d, cy+d), (cx-d, cy-d)], TEAL, 2)
    c.line([(cx-d, cy-d), (cx+d, cy+d)], MUTED, 1.5)
    c.dot(cx, cy, 5, WHITE)
    c.dot(cx-d, cy-d, 7, CORAL)
    c.dot(cx+d, cy+d, 7, GOLD)
    c.line([(348, 92), (348, 392)])

    def scale(value):
        return 386 + (value + 1.5) * 100

    def track(y, lower, upper):
        c.line([(386, y), (786, y)], GUIDE, 2)
        c.line([(scale(lower), y), (scale(upper), y)], WHITE, 4)
        for value, color in [(lower, CORAL), (upper, GOLD)]:
            c.dot(scale(value), y, 7, color)
            number = f"{value:.2f}" if abs(value) >= 0.005 else "0.00"
            c.label(scale(value), y+25, number, 17, color, "mono", "mm")

    c.label(380, 106, "Before clipping", 20, WHITE, "bold")
    c.label(800, 106, "x − y + 0.5", 20, MUTED, "mono", "rm")
    c.label(380, 270, "After ReLU", 20, WHITE, "bold")
    c.label(800, 270, "max(0, x − y + 0.5)", 18, MUTED, "mono", "rm")
    for y in (166, 329):
        c.box(386, y-15, scale(0), y+15, "#3A2C39")
        c.line([(scale(0), y-21), (scale(0), y+13)], CORAL)
        c.label(scale(0), y-32, "0", 15, MUTED, "mono", "mm")
    track(166, lo, hi)
    track(329, max(0, lo), max(0, hi))
    c.label(380, 227, "Radius", 17, MUTED)
    c.label(800, 227, f"2r = {2*radius:.2f}", 19, TEAL, "mono", "rm")
    c.label(380, 389, "Radius", 17, MUTED)
    c.label(800, 389, f"{(hi-max(0, lo))/2:.2f}", 19, TEAL, "mono", "rm")
    return c.finish()

if __name__ == "__main__":
    frames = [frame(i) for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=90, loop=0, optimize=True)
