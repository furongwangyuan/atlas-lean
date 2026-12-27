"""Replay two 64-bin shared partitions without solving any search problem."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import UNIT, enc
from grid_example import band, cumulative

# Numerators of exp(-5k/2) in increasing order, including only interior cuts.
UNIFORM = (
    200, 680, 1223, 1799, 2395, 3001, 3611, 4221, 4828,
    5428, 6019, 6599, 7165, 7715, 8246, 8757, 9245, 9709,
    10148, 10561, 10947, 11307, 11642, 11953, 12241, 12508, 12756,
    12986, 13200, 13399, 13584, 13757, 13919, 14071, 14214, 14348,
    14474, 14593, 14706, 14813, 14914, 15010, 15101, 15188, 15270,
    15348, 15423, 15494, 15562, 15627, 15689, 15748, 15805, 15859,
    15911, 15961, 16009, 16055, 16099, 16142, 16184, 16226, 16271,
)
GUIDED = (
    3198, 10858, 19542, 28748, 38289, 47976, 57742, 67508, 77198,
    86812, 96290, 105584, 114656, 123444, 131931, 140096, 147914, 155329,
    162344, 168956, 175144, 180903, 186267, 191241, 195862, 200142, 204108,
    207788, 211200, 214380, 217344, 220116, 222710, 225141, 227424, 229568,
    231592, 233503, 235309, 237016, 238630, 240166, 241623, 243008, 244323,
    245578, 246772, 247912, 249000, 250036, 251028, 251976, 252882, 253749,
    254580, 255375, 256140, 256875, 257586, 258276, 258951, 259626, 260340,
)


def verify(numerators, denom):
    assert len(numerators) == 63
    cuts = [Q(x, denom)**4 for x in (0, *numerators, denom)]
    assert all(a < b for a, b in zip(cuts, cuts[1:]))
    mass = enc(0)
    prediction = {v: enc(0) for v in (5, 20, 40)}
    for a, b in zip(cuts, cuts[1:]):
        g = cumulative(a, 0) - cumulative(b, 0)
        h = cumulative(a, 10) - cumulative(b, 10)
        assert enc(0) < g and a*g < h < b*g
        mass = mass+g
        prediction[5] += (g*h).sqrt()
        prediction[20] += h*h/g
        prediction[40] += (h*h)*(h*h)/(g*g*g)
    assert mass.lo <= UNIT <= mass.hi
    signed = {v: val-band(v) for v, val in prediction.items()}
    assert signed[20] < enc(0) and signed[40] < enc(0) < signed[5]
    total = signed[5]-signed[20]-signed[40]
    print('Denominator', denom)
    for v in signed:
        print('Predicted minus true at', v, signed[v].display(18))
    print('Sum of absolute errors', total.display(20))
    return total, signed


def main():
    a, first = verify(UNIFORM, 16384)
    b, second = verify(GUIDED, 262144)
    assert enc(Q('0.0001058775729')) < a < Q('0.0001058775730')
    assert enc(Q('0.0001058750720')) < b < Q('0.0001058750721')
    assert b < a and second[5] < first[5] and first[40] < second[40]
    assert second[20] < first[20]
    print('Decrease in sum', (a-b).display(24))
    print('Increase in absolute error at 20', (first[20]-second[20]).display(24))


if __name__ == '__main__':
    main()
