# Three squares containing the first thirty oblongs

The squares have sides 66, 106 and 98. Together they use every rectangle of dimensions k by k+1 for 1 ≤ k ≤ 30 exactly once. They also use seven larger oblongs, with labels 34, 36, 41, 46, 47, 56, 58. These seven additional pieces leave the exact-prefix problem open.

| Side | Labels k |
| --- | --- |
| 66 | 1, 6, 7, 8, 11, 16, 17, 18, 29, 30, 36 |
| 106 | 2, 3, 5, 9, 10, 12, 23, 24, 25, 34, 46, 47, 58 |
| 98 | 4, 13, 14, 15, 19, 20, 21, 22, 26, 27, 28, 41, 56 |

The coordinate file uses rows [k, x, y, width, height], with the origin at a corner of each square. The checker verifies the dimensions, tests every occupied unit cell for overlap, and checks all cells and all labels. Run `python3 check_oblongs.py` in this directory.

I generated candidate inventories from planar horizontal-segment graphs, using the relations width = height ± 1 and grouping some adjacent labels into a larger rectangle. A separate skyline search reconstructed each placement solely from its labels. The coordinate checker below reads only those placements.

[Original question](https://mathoverflow.net/questions/314229)
