"""Rebuild both instances and check the observed grid and its Boolean assignment."""
from math import gcd
from pathlib import Path
from make_model import build_model

HERE = Path(__file__).resolve().parent
SIDE = 6
N = SIDE*SIDE
LABELS = range(1, N+1)

def score(cells):
    return sum(gcd(a, b) * ((i//SIDE-j//SIDE)**2 + (i%SIDE-j%SIDE)**2)
               for i, a in enumerate(cells) for j, b in enumerate(cells[:i]))

def check_opb(model, true_variables):
    checked = 0
    for line in model.splitlines():
        if line.startswith('*'):
            continue
        terms = line.split()
        operator, bound, terminator = terms[-3:]
        assert terminator == ';'
        value = sum(int(coef) for coef, var in zip(terms[:-3:2], terms[1:-3:2])
                    if int(var[1:]) in true_variables)
        assert (value == int(bound) if operator == '=' else value >= int(bound)), line
        checked += 1
    return checked

def normalize(grid):
    cells = {a: divmod(p, SIDE) for p, a in enumerate(grid)}
    row, col = cells[N]
    flip_row, flip_column = 2*row < SIDE-1, 2*col < SIDE-1
    transpose = abs(2*row - (SIDE-1)) > abs(2*col - (SIDE-1))
    position = {}
    for a, (r,c) in cells.items():
        if flip_row:
            r = SIDE-1-r
        if flip_column:
            c = SIDE-1-c
        if transpose:
            r,c = c,r
        position[a] = r*SIDE+c
    classes = [[1,19,23,29,31], [5,25], [9,27], [16,32]]
    for group in classes:
        for a,p in zip(group, sorted(position[a] for a in group)):
            position[a] = p
    return position

def main():
    grid = list(map(int,(HERE/'grid.txt').read_text().split()))
    assert sorted(grid) == list(LABELS)
    assert score(grid) == 21350
    position = normalize(grid)
    normalized = [0]*N
    for a,p in position.items():
        normalized[p] = a
    assert score(normalized) == 21350
    model, names = build_model(SIDE,21350)
    assert model.encode() == (HERE/'score-21350.opb').read_bytes()
    assert build_model(SIDE,21351)[0].encode() == (HERE/'score-21351.opb').read_bytes()
    true = {names['board',a,p] for a,p in position.items()}
    for d in range(2,N//2+1):
        for axis in (0,1):
            total = sum(2*divmod(position[a],SIDE)[axis]+1-SIDE for a in range(d,N+1,d))
            true.add(names['moment',d,axis,total])
    count = check_opb(model,true)
    print(f'Grid score 21,350. Both OPB instances reproduce byte for byte.')
    print(f'The normalized witness satisfies all {count} constraints at 21,350.')
    stored = set(map(int,(HERE/'true-variables.txt').read_text().split()))
    assert true == stored

if __name__ == '__main__':
    main()
