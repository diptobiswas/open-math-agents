import json
from pathlib import Path
from skyline import audit

boards = json.loads(Path(__file__).with_name("oblongs.json").read_text())
assert [audit(board) for board in boards] == [66, 106, 98]
labels = [tile[0] for board in boards for tile in board]
assert len(labels) == len(set(labels))
assert set(labels) == set(range(1, 31)) | {34, 36, 41, 46, 47, 56, 58}
print("Verified three squares, labels 1 through 30, and seven extra labels.")
