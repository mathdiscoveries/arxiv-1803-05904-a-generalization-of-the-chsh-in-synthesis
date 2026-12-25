"""Average the cut imbalance exactly over both layers of a four-label path."""

# Standard Library
from fractions import Fraction
from itertools import product

# First Party
from ouropen_emit import Emitter


def mean_excess(counts, edges):
    total = 0
    for signs in product((-1, 1), repeat=len(edges)):
        total += abs(2 * sum(s * (counts[i] - counts[j])
                             for s, (i, j) in zip(signs, edges)))
    return Fraction(total, 2**len(edges))


def main():
    out = Emitter()
    layers = (((0, 1), (2, 3)), ((1, 2), ))
    cuts = 0
    for n in product(range(2), repeat=4):
        if len(set(n)) == 1:
            continue
        out.check(f'edge_{cuts}', any(a != b for a, b in zip(n, n[1:])))
        cost = sum(mean_excess(n, edges) for edges in layers)
        out.check(f'imbalance_{cuts}', cost >= 1)
        cuts += 1
    out.check('all_cuts', cuts == 2**4 - 2)
    out.emit('cuts', cuts, note='Nonconstant binary cuts of the path')
    out.save()


if __name__ == '__main__':
    main()
