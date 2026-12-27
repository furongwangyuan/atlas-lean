"""Rebuild the Theis inputs and check each supplementary theorem with Lean."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = [
    'MathlibExt.Analysis.SpecialFunctions.ExponentialIntegral.E1.EulerConstantNormalization',
    'PhyslibExt.EarthScience.Theis',
    'PhyslibExt.EarthScience.Theis.Basic',
    'PhyslibExt.EarthScience.Theis.Drawdown',
    'PhyslibExt.EarthScience.Theis.Series',
    'PhyslibExt.EarthScience.Theis.Uniqueness',
    'PhyslibExtTest.EarthScience.Theis',
    'WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted',
]
SUPPLEMENTS = [
    'Ratio',
    'Conditioning',
    'Measurements',
    'Bands',
    'Envelope',
    'Storage',
]
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def run_check(name, destination, env):
    directory = destination if name == 'CheckTogether' else HERE
    source = directory / (name + '.lean')
    data = source.read_text(encoding='utf-8')
    expected = re.findall(r'^#print axioms ([\w.]+)$', data, re.M)
    if not expected or len(set(expected)) != len(expected):
        raise RuntimeError(f'Missing or duplicate reports in {source.name}')
    print(f'Checking {source.name}', flush=True)
    command = ['lake', 'env', 'lean', '-DwarningAsError=true', '-DautoImplicit=false',
               '-DrelaxedAutoImplicit=false',
               '--root=' + str(directory), '-o', str(destination / (name + '.olean')), str(source)]
    result = subprocess.run(command, env=env, cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", result.stdout, re.M)
    if len(reports) != len(expected) or len({name for name, _ in reports}) != len(expected):
        raise RuntimeError('Unexpected number of axiom reports in ' + source.name)
    for label, (full_name, deps) in zip(expected, reports):
        if full_name != label and not full_name.endswith('.' + label):
            raise RuntimeError(f'Expected {label}, got {full_name}')
        extra = set(deps.split(', ')) - STANDARD
        if extra:
            raise RuntimeError(f'Unexpected axioms for {full_name}: {extra}')
    return {key for key, _ in reports}


def main():
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    extras = set()
    for name in SUPPLEMENTS:
        data = (HERE / (name + '.lean')).read_text(encoding='utf-8')
        extras.update(re.findall(r'^import (Mathlib\.[.\w]+)$', data, re.M))
    subprocess.run(['lake', 'build', *BASE, *sorted(extras)], cwd=ROOT, env=env, check=True)
    with tempfile.TemporaryDirectory(prefix='aquifer-response-') as temp:
        env['LEAN_PATH'] = os.pathsep.join(filter(None, (temp, env.get('LEAN_PATH'))))
        found = set()
        for name in SUPPLEMENTS:
            checked = run_check(name, Path(temp), env)
            if found & checked:
                raise RuntimeError('Duplicate theorem across files')
            found.update(checked)
        imports = ''.join('import ' + key + '\n' for key in SUPPLEMENTS)
        reports = ''.join('#print axioms ' + key + '\n' for key in sorted(found))
        together = Path(temp) / 'CheckTogether.lean'
        together.write_text(imports + '\n' + reports, encoding='utf-8')
        if run_check('CheckTogether', Path(temp), env) != found:
            raise RuntimeError('Unexpected joint environment')
    print(f'Checked {len(found)} axiom reports across {len(SUPPLEMENTS)} supplements.')


if __name__ == '__main__':
    main()
