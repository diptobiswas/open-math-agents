"""Produce or independently replay integer dual bounds for 3-free numbers."""
import argparse
import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from three_free_joint_prices import SCALE, build, choose, evaluate, large

CORE = (5, 7, 13, 19)
SPLITS = (31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163)
LOG2_LOWER = 6931471800
assert SCALE * 2 * sum(Fraction(1, (2*i+1)*3**(2*i+1)) for i in range(12)) > LOG2_LOWER

def certify(k, state, level, cert, generate, records):
    key = ','.join(str(state[p] or 0) for p in (*CORE,*SPLITS[:level]))
    if generate:
        bound, prices = choose(k, state)
        if bound < LOG2_LOWER:
            cert[key] = list(prices)
    if key in cert:
        prices = cert[key]
        assert all(type(t) is int for t in prices)
        bound = evaluate(k, state, prices)
        assert bound < LOG2_LOWER, (key, bound)
        records.append((key, bound))
        return
    assert level < len(SPLITS), (key, bound if generate else 'missing certificate')
    p = SPLITS[level]
    for exp in (1, None):
        certify(k, {**state, p:exp}, level+1, cert, generate, records)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('k', type=int)
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    assert args.k>0
    dest = Path(__file__).with_name('three-free-prices-'+str(args.k)+'.json')
    cert = {} if args.generate else json.loads(dest.read_text())
    records = []
    for exps in product((2,None), (1,None), (1,None), (1,None)):
        certify(args.k, dict(zip(CORE,exps)), 0, cert, args.generate, records)
    assert len(records) == len(cert)
    if args.generate:
        dest.write_text(json.dumps(cert,indent=1)+'\n')
    worst = max(records,key=lambda r:r[1])
    print('exceptional count <=', args.k, 'cases',len(records),'worst integer log bound',worst,
          'strict lower bound for scaled log 2', LOG2_LOWER,flush=True)
