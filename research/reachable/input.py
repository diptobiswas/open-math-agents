from fractions import Fraction
from pathlib import Path

values = {Fraction(1)}
for level in range(6):
    ordered = sorted(values)
    Path(f'round{level}.txt').write_text(''.join(f'{x.numerator} {x.denominator}\n' for x in ordered))
    components = {part for x in values for part in (x.numerator, x.denominator)}
    print(level, len(values), len(components), max(components))
    if level == 5:
        break
    values = {v for i, x in enumerate(ordered) for y in ordered[i:]
              for v in (x+y, y-x, x*y, x/y if y else 0, y/x if x else 0)}
