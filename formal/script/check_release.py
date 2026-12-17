"""Cross-check v1.3.0 metadata, statement references and exact examples.

Only the Python standard library is needed. This script checks consistency
of files. Use parallel_audit.py for kernel verification, verify.py for the
numerical programs and check_pdfs.py for actual page comparisons.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import csv
import re
import sys


BASE = Path(__file__).resolve().parents[2]
INDEX = BASE / 'checks'


def rows(name):
    with (BASE / name).open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def digest(path):
    return sha256((BASE / path).read_bytes()).hexdigest()


def proofs():
    paths = [p for d in ('code', 'formal/lean') for p in (BASE / d).glob('*.lean')]
    modules = {p.stem: p for p in paths}
    assert len(paths) == len(modules) == 934
    imports = {}
    for name, path in modules.items():
        names = re.findall(r'^import\s+(\w+)\s*$', path.read_text(), re.M)
        imports[name] = set(names) & set(modules)

    def closure(*roots):
        todo = list(roots)
        result = set()
        while todo:
            name = todo.pop()
            if name not in result:
                result.add(name)
                todo.extend(imports[name])
        return result

    operational = closure('PrimeInstrument', 'PrimeCompression')
    planar = closure('ATGPrime', 'ATGComposite')
    papers = dict(odd_prime=closure('ATGPrime') | operational,
                  composite=closure('ATGComposite'), strange=closure('PaperStrange'),
                  seven=closure('PaperSeven'), field=closure('PaperField'),
                  deterministic=closure('PaperDeterministic'))
    assert [len(x) for x in papers.values()] == [298, 355, 456, 374, 366, 435]
    used = set.union(*papers.values())
    assert len(used) == 897
    full = rows('checks/lean.csv')
    counts = {Path(r['source']).stem: int(r['theorem_declarations_including_generated'])
              for r in full}
    assert len(counts) == len(full) == len(modules)
    assert set(counts) == set(modules)
    extra = {'PrimeSend', 'PrimeInstrument', 'PrimeUnitary', 'PrimeMeasurement',
             'PrimeMixture', 'PrimeCompression'}
    six = {n for n in modules if n not in extra and not n.startswith(('Geo', 'ATG'))}
    batches = dict(six=six, geometry=planar, circuits=operational)
    assert set.union(*batches.values()) == set(modules)
    for r in full:
        path = BASE / r['source']
        n = path.stem
        assert path == modules[n] and r['sha256'] == digest(path), n
        assert r['dependency_check'] == 'pass'
        assert set(r['clean_batches'].split()) == {k for k, v in batches.items() if n in v}, n
    audits = rows('checks/batches.csv')
    assert len(audits) == len(batches) and {r['batch'] for r in audits} == set(batches)
    for r in audits:
        names = batches[r['batch']]
        assert len(names) == int(r['modules']) and r['status'] == 'pass'
        assert all(imports[m] <= names for m in names)
        assert int(r['theorem_declarations_including_generated']) == sum(counts[m] for m in names)
        assert set(r['transitive_axioms'].split()) == {'propext', 'Classical.choice', 'Quot.sound'}
    links = rows('checks/paper-modules.csv')
    assert len(links) == len(used) and {Path(r['path']).stem for r in links} == used
    for r in links:
        n = Path(r['path']).stem
        assert all(int(r[k]) == int(n in v) for k, v in papers.items()), n
        assert int(r['theorem_declarations']) == counts[n]
        assert modules[n] == BASE / r['path'] and r['sha256'] == digest(r['path'])
    for table, size in [('generated', 180), ('calculations', 17)]:
        checks = rows('checks/' + table + '.csv')
        assert len(checks) == len({r['source'] for r in checks}) == size
        assert all(digest(r['source']) == r['sha256'] for r in checks)
    print(f'{len(used)} modules in the paper indices, {len(full)} overall, '
          f'{sum(counts.values()):,} recorded theorem declarations including generated ones.')


def claims():
    text = (INDEX / 'RESULTS.md').read_text()
    manuscripts = rows('checks/manuscripts.csv')
    assert [int(m['pages']) for m in manuscripts] == [21, 15, 12, 9, 10, 8]
    assert all(digest(m['paper']) == m['sha256'] for m in manuscripts)
    pages = {m['paper']: int(m['pages']) for m in manuscripts}
    found = []
    for line in text.splitlines():
        if '| [TeX]' not in line:
            continue
        name, _, page, tex, query, printed = (s.strip() for s in line.strip('|').split('|'))
        m = re.fullmatch(r'\[(\d+)\]\(\.\./(papers/[^)]+\.pdf)#page=\1\)', page)
        assert m and 0 < int(m[1]) <= pages[m[2]], page
        m = re.fullmatch(r'\[TeX\]\(\.\./(manuscripts/\w+/body.tex)#L(\d+)\)', tex)
        assert m, tex
        source = (BASE / m[1]).read_text().splitlines()
        kind, number = name.split()
        token = {'Theorem': 'thm', 'Lemma': 'lem', 'Proposition': 'prop', 'Corollary': 'cor'}[kind]
        assert source[int(m[2]) - 1].startswith(r'\begin{' + token + '}')
        first = int(re.search(r'#L(\d+)', query)[1])
        heading = (INDEX / 'PaperStatements.lean').read_text().splitlines()[first - 2]
        assert heading.startswith('-- ') and re.search(r'\b' + re.escape(number) + r'\b', heading)
        qline = (INDEX / 'PaperStatements.lean').read_text().splitlines()[first - 1]
        first_out = int(re.search(r'#L(\d+)', printed)[1])
        assert qline.split()[1] in (INDEX / 'statements.txt').read_text().splitlines()[first_out - 1]
        found.append((m[1], int(m[2])))
    actual = {(str(p.relative_to(BASE)), j) for p in (BASE / 'manuscripts').glob('*/body.tex')
              for j, line in enumerate(p.read_text().splitlines(), 1)
              if re.match(r'^\\begin\{(thm|lem|prop|cor)\}', line)}
    assert set(found) == actual and len(actual) == len(found) == 41
    for path, left, right in re.findall(r'\]\(([^)]+?)#L(\d+)(?:-L(\d+))?\)', text):
        assert 1 <= int(left) <= int(right or left) <= len((INDEX / path).read_text().splitlines())
    for folder, count in [('', 210), ('geometry', 22), ('circuits', 9)]:
        src = (INDEX / folder / 'PaperStatements.lean').read_text()
        types = (INDEX / folder / 'statements.txt').read_text().splitlines()
        names = re.findall(r'^#(?:print|check) ([\w.]+)$', src, re.M)
        assert len(names) == count
        last = -1
        for name in names:
            prefix = re.compile(r'^(?:@\[reducible\] )?(?:def |structure |inductive )?'
                                + re.escape(name) + r'(?=\s|[.]\{|$)')
            indices = [j for j, line in enumerate(types) if prefix.match(line)]
            assert len(indices) == 1 and indices[0] > last, name
            last = indices[0]
    print('All 41 numbered statements and 241 queries have matching index entries or outputs.')


def examples():
    data = list((BASE / 'data').glob('*.csv'))
    assert len(data) == 26 and sum(len(rows(f)) for f in data) == 21591
    seven = rows('data/seven_first.csv')
    triples = set()
    values = Counter()
    for r in seven:
        word = r['word']
        assert len(word) == 7 and set(word) <= set('IXYZ')
        t = tuple(word.count(c) for c in 'XYZ')
        triples.add(t)
        result = int(r['adaptive']), int(r['fixed'])
        values[result] += 1
        assert (result[0] == 48) == (sorted(t) in ([0, 0, 7], [1, 2, 2], [2, 2, 2]))
        for k in ('a', 'd', 're', 'im'):
            assert sum(int(r[s + '_' + k]) for s in ('positive', 'negative')) == (
                result[0] if k in ('a', 'd') else 0)
    assert triples == {t for t in product(range(8), repeat=3) if 1 <= sum(t) <= 7}
    assert values == {(48, 32): 7, (32, 32): 72, (0, 0): 40}
    source = (BASE / 'code/ExactSmall.lean').read_text().split('def num :')[1]
    literal = [list(map(int, s.split(','))) for s in re.findall(r'!\[([0-9,\-]+)\]', source)]
    records = rows('data/isometry.csv')
    assert all(int(r['row']) == i and int(r['denominator']) == 64 for i, r in enumerate(records))
    assert len(literal) == 24 and literal == [[int(r[f'c{i}']) for i in range(5)] for r in records]
    assert all(sum(r[i] * r[j] for r in literal) == 4096 * (i == j)
               for i, j in product(range(5), repeat=2))
    quadratic = rows('data/squarefree.csv')
    ds = [d for d in range(2, 4097) if all(d % (i*i) for i in range(2, isqrt(d) + 1))]
    assert [int(r['d']) for r in quadratic] == ds and len(ds) == 2490
    for d, row in zip(ds, quadratic):
        r = {k: int(v) for k, v in row.items()}
        assert sum(r[k] ** 2 for k in 'abce') == d
        assert r['min_qubits'] == 1 + (d % 8 == 7)
        assert r['k'] == d.bit_length() and r['success_numerator'] == d + 1
        assert r['success_denominator'] == 2 ** r['k']
        assert r['deterministic'] == (2 ** r['k'] == d + 1)
    print('26 data tables, 119 first checks, a 24-by-5 isometry and 2,490 quadratic examples agree.')


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without -O so that assertions are enabled.')
    claims()
    examples()
    proofs()
