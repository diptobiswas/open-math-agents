"""Check the JSON witness directly by expanding tile coordinates in a square window."""
import json
import sys
from pathlib import Path


def check(size):
    source = Path(__file__).with_name("diagonal-5-5-5-6.json")
    data = json.loads(source.read_text())
    anchors = {tuple(a) for a in data["anchors"]}
    h, w = data["height"], data["width"]
    p, q = data["rowPeriod"], data["colPeriod"]
    covered = bytearray(size * size)
    for row in range(size):
        for col in range(size):
            m, d = min(row, col), abs(row - col)
            if m >= h:
                m = h + (m - h) % p
            if d >= w:
                d = w + (d - w) % q
            y, x = (m, m+d) if row <= col else (m+d, m)
            for i in (0, 2):
                for j in (0, 2):
                    if (y, x, i, j) not in anchors:
                        continue
                    tile = {(row+i, col+t) for t in range(3)}
                    tile.update((row+t, col+j) for t in range(3))
                    assert len(tile) == 5
                    for r, c in tile:
                        if r < size and c < size:
                            k = r * size + c
                            if covered[k]:
                                raise ValueError(f"overlap at {(r, c)}")
                            covered[k] = 1
    holes = [divmod(k, size) for k, count in enumerate(covered) if not count]
    assert holes == [tuple(pt) for pt in data["holes"] if max(pt) < size]
    print(f"{size} by {size}: {sum(covered)} singly covered cells, holes {holes}")


if __name__ == "__main__":
    for size in map(int, sys.argv[1:] or ["24", "257", "1000"]):
        check(size)
