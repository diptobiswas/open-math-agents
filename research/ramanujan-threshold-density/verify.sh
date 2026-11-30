#!/usr/bin/env bash
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$1" && pwd)
pnt=$(cd "$2" && pwd)
oma=$(cd "$3" && pwd)
[[ $(git -C "$pnt" rev-parse HEAD) == 55270df807213fc3584523d09e0311d7dc073ff5 ]]
[[ $(git -C "$formal" rev-parse HEAD) == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
lean=$(cd "$formal" && elan which lean)
formal_path=$(cd "$formal" && lake env printenv LEAN_PATH)
pnt_path=$(cd "$pnt" && lake env printenv LEAN_PATH)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
mkdir OMAStatements
cp "$oma/statements/oeis-a192821.lean" OMAStatements/S_oeis_a192821.lean
cp "$sources/FullSolution.lean" "$sources/AllLevels.lean" .
export LEAN_PATH="$scratch:$pnt_path:$formal_path"
"$lean" -o OMAStatements/S_oeis_a192821.olean OMAStatements/S_oeis_a192821.lean
"$lean" -o FullSolution.olean FullSolution.lean
"$lean" -o AllLevels.olean AllLevels.lean
cat > Audit.lean <<'LEAN'
import AllLevels
example : type_of% @OMA.S_oeis_a192821.main := OMA.solution
#print axioms OMA.solution
#print axioms DerivedRamanujan.third_prime_index_limit
#print axioms DerivedRamanujan.index_all
#print axioms DerivedRamanujan.eventual_bound
LEAN
"$lean" Audit.lean | tee audit.log
python3 - <<'PY'
from pathlib import Path
lines = Path('audit.log').read_text().splitlines()
names = ['OMA.solution', 'DerivedRamanujan.third_prime_index_limit', 'DerivedRamanujan.index_all',
         'DerivedRamanujan.eventual_bound']
assert len(lines) == len(names), lines
for name, line in zip(names, lines):
    assert line.split("'")[1] == name, line
    assert set(line.split('[')[1].rstrip(']').split(', ')) == {'propext', 'Classical.choice', 'Quot.sound'}, line
PY
