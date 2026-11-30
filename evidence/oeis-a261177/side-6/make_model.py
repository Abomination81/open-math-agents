"""Produce the integer Boolean threshold model used by the VeriPB certificate."""
from collections.abc import Iterable
from math import gcd, isqrt
from pathlib import Path
import argparse

def same_gcd_profile(first, second, labels):
    return all(gcd(first, other) == gcd(second, other)
               for other in labels if other not in (first, second))

def build_model(side: int, target: int):
    size = side * side
    labels = range(1, size + 1)
    points = [(2*r + 1 - side, 2*c + 1 - side)
              for r in range(side) for c in range(side)]
    radii = [x*x + y*y for x, y in points]
    groups = {d: range(d, size + 1, d) for d in range(1, size//2 + 1)}
    totient = {d: sum(gcd(i, d) == 1 for i in range(1, d + 1)) for d in groups}
    anchor = next((a for a in reversed(labels)
                   if all(a == b or not same_gcd_profile(a, b, labels) for b in labels)), None)
    weights = {a: sum(totient[d] * len(group) for d, group in groups.items()
                      if a in group) for a in labels}
    parity = {d: (len(group) * (side-1)) % 2 for d, group in groups.items()}
    sorted_weights = sorted(weights.values())
    sorted_radii = sorted(radii)
    max_radial = sum(w*r for w, r in zip(sorted_weights, sorted_radii))
    budget = max_radial - 4*target - 2*sum(totient[d]*parity[d] for d in groups)
    beta = {sorted_radii[0]: 0}
    for j in range(1, size):
        before, after = sorted_radii[j-1:j+1]
        if before != after:
            beta[after] = beta[before] + (after-before)*sorted_weights[j-1]
    alpha = {a: max(weights[a]*r - beta[r] for r in beta) for a in labels}
    assert sum(alpha.values()) + sum(beta[r] for r in radii) == max_radial
    names = {}
    constraints = []

    def variable(key):
        names[key] = len(names) + 1
        return names[key]

    def add(terms: Iterable, operator: str, bound: int):
        lhs = ' '.join(f'{coefficient:+d} x{index}' for coefficient, index in terms
                       if coefficient)
        constraints.append(f'{lhs} {operator} {bound} ;')

    def exactly_one(indices):
        add(((1, var) for var in indices), '=', 1)

    placement = {}
    deficit = []
    for a in labels:
        for p, (x, y) in enumerate(points):
            gap = alpha[a] + beta[radii[p]] - weights[a]*radii[p]
            assert gap >= 0
            if gap <= budget and (a != anchor or 0 <= x <= y):
                var = variable(('board', a, p))
                placement[a, p] = var
                deficit.append((gap, var))
        exactly_one(v for (label, p), v in placement.items() if label == a)
    for p in range(size):
        exactly_one(v for (a, cell), v in placement.items() if cell == p)
    for a in labels:
        for b in range(a+1, size+1):
            if same_gcd_profile(a, b, labels):
                right = [(p, v) for (label, p), v in placement.items() if label == b]
                left = [(-p, v) for (label, p), v in placement.items() if label == a]
                add(right + left, '>=', 1)
    for d, group in groups.items():
        if d == 1:
            continue
        cap = isqrt(budget//totient[d] + parity[d])
        for axis in (0, 1):
            moment = []
            for value in range(-cap, cap+1):
                if value % 2 == parity[d]:
                    var = variable(('moment', d, axis, value))
                    moment.append((value, var))
                    deficit.append((totient[d]*(value*value-parity[d]), var))
            exactly_one(var for value, var in moment)
            positions = [(points[p][axis], var)
                         for (a, p), var in placement.items() if a % d == 0]
            add(positions + [(-v, var) for v, var in moment], '=', 0)
    add([(-cost, var) for cost, var in deficit], '>=', -budget)
    equalities = sum(' = ' in line for line in constraints)
    header = (f'* #variable= {len(names)} #constraint= {len(constraints)}'
              f' #equal= {equalities} intsize= 32')
    model = '\n'.join([header, *constraints]) + '\n'
    return model, names

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('side', type=int)
    parser.add_argument('threshold', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    model, _ = build_model(args.side, args.threshold)
    args.output.write_text(model)
