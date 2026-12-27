"""Adapt the auxiliary mesh using a coarser feasible shared partition."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from continuous_bounds import bound, from_mesh, measures, optimize


def guided(pieces):
    """Subdivide each coarse bin equally in exp(-5k/2)."""
    base, n = 1024, 64
    assert 8 <= pieces <= 256 and pieces % 2 == 0
    indices, centers, _ = measures(base)
    _, choice, _ = optimize(centers, n)
    selected = [0, *(indices[i] for i in choice), base]
    denom = base*pieces
    nodes = [a*pieces+(b-a)*j for a, b in zip(selected, selected[1:])
             for j in range(pieces)]
    # Retain the two endpoints, keeping the erfc arguments in range.
    nodes = [i for i in nodes if 2048*(denom-i) >= denom] + [denom]
    assert set(pieces*i for i in selected).issubset(nodes)
    print('Coarse bins', n, 'subdivisions per bin', pieces, 'usable cells', len(nodes)-1,
          flush=True)
    result = bound(*from_mesh(nodes, denom), denom, n)
    assert result.lo > 0
    return result


if __name__ == '__main__':
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python3 guided_mesh.py [subdivisions]')
    guided(int(sys.argv[1]) if len(sys.argv) == 2 else 64)
