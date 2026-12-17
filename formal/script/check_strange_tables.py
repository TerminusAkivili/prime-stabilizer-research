"""Compare the tables in Paper 3 with the integer Lean rows and policy data.

This checks transcription and exact arithmetic. For the measurement amplitudes,
also run code/replay.py and code/phase_replay.py. The proof that these are the
optima imports PaperStrange and does not invoke this script.
"""
import csv
import re
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AIMS = ('flat', 'reflection', 'either', 'xi', 'conjugate')


def rows(name):
    with (ROOT / 'data' / (name + '.csv')).open(newline='', encoding='utf-8') as f:
        yield from csv.DictReader(f)


def numbers(s):
    return tuple(map(int, s.split(',')))


def source_tables():
    tex = (ROOT / 'manuscripts/strange/body.tex').read_text(encoding='utf-8')
    blocks = re.findall(r'\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule', tex, re.S)
    assert len(blocks) == 5
    tables = []
    for block in blocks:
        lines = block.replace(r'\midrule', '').strip().split(r'\\')
        tables.append([[entry.strip().strip('$') for entry in line.split('&')]
                       for line in lines if line.strip()])
    return tex, tables


def weights(table, last):
    src = (ROOT / 'code/TernaryWeightRows.lean').read_text(encoding='utf-8')
    pattern = r'\| ([456]),(\d) => ⟨⟨([0-9,]+)⟩,⟨([0-9,]+)⟩,(\d+),(\d+)⟩'
    values = {}
    for n, w, fixed, adaptive, a, b in re.findall(pattern, src):
        key = int(n), int(w)
        assert key not in values
        values[key] = numbers(fixed), numbers(adaptive), (int(a), int(b), int(b))
    keys = [(n, w) for n in range(4, 7) for w in range(1, n + 1)]
    assert sorted(values) == keys
    records = {}
    counts = Counter()
    for r in rows('orbit_values'):
        n, j = int(r['copies']), int(r['index'])
        totals = tuple(map(int, r['adaptive_masses'].split()))
        assert int(r['denominator']) == 6**n and len(totals) == 3**(n-3)
        counts[r['target']] += len(totals)
        if n == 4:
            assert (n, j, r['target']) not in records
            records[n, j, r['target']] = (int(r['fixed_mass']), totals)
    assert counts == Counter({q: 7393 for q in AIMS})
    assert len(records) == 20
    for (n, w, q), (fixed, v) in records.items():
        i = AIMS.index(q)
        f, a, first = values[n, w]
        assert (f[i], a[i]) == (fixed, sum(v))
        if q == 'flat':
            assert first == v
    choices = {(4, w): 364 for w in range(1, 5)}
    for name, size in [('prefix_values', 11), ('phase_bounds', 30)]:
        seen = set()
        for r in rows(name):
            n, w = int(r.get('copies', 6)), int(r['weight'])
            i = AIMS.index(r.get('target', 'flat'))
            assert (n, w, i) not in seen
            seen.add((n, w, i))
            count = int(r.get('choices') or r['second_directions'])
            assert choices.setdefault((n, w), count) == count
            f, a, first = values[n, w]
            totals = tuple(int(r['adaptive_mass' + str(j)]) for j in range(3))
            assert int(r['fixed_total']) == f[i] and int(r['denominator']) == 6**n
            assert int(r['adaptive_total']) == a[i] == sum(totals)
            if i == 0:
                assert totals == first
        assert len(seen) == size
    assert len(table) == len(keys) and len(last) == 6
    for key, row in zip(keys, table):
        f, a, first = values[key]
        assert tuple(map(int, row)) == (*key, choices[key], *first, f[0])
        assert a[0] == sum(first)
    for w, row in enumerate(last, 1):
        a = values[6, w][1]
        assert tuple(map(int, row)) == (w, *a[:4]) and a[3] == a[4]
    return {(n, q, role): Fraction(max(values[n, w][k][i] for w in range(1, n+1)), 6**n)
            for n in range(4, 7) for i, q in enumerate(AIMS)
            for k, role in enumerate(('fixed', 'adaptive'))}


def records(tex, tables, optimum):
    main, directions, corrections = tables[:3]
    objectives = {'R': 'reflection', r'T_\xi': 'xi', r'T_{\bar\xi}': 'conjugate',
                  r'T_\xi$ or $T_{\bar\xi}': 'either', 'Any equatorial state': 'flat'}
    seen = set()
    for inputs, label, fixed, adaptive in main:
        for n in numbers(inputs):
            key = n, objectives[label]
            assert key not in seen
            seen.add(key)
            assert (Fraction(fixed), Fraction(adaptive)) == (
                optimum[*key, 'fixed'], optimum[*key, 'adaptive'])
    assert seen == {(4, 'reflection'), (5, 'reflection')} | {(6, q) for q in AIMS}
    for n in (4, 5):
        for role in ('fixed', 'adaptive'):
            assert optimum[n, 'reflection', role] == optimum[n, 'flat', role]
    assert [(r[0], r[3]) for r in directions] == [
        ('s_1=0', r's_2,s_3\ne0'), ('s_1=1,2', 's_2=0')]
    corrections = {row[j]: row[j+1].strip('()') for row in corrections for j in (0, 2)}
    assert len(corrections) == 10
    choices = [tuple(re.fullmatch(r'\\texttt\{(\d+)\}', x)[1] for x in row[1:3])
               for row in directions]
    assert len(choices) == 2
    totals, accepted = defaultdict(Fraction), defaultdict(Fraction)
    mass = defaultdict(Counter)
    paths, actual, examples = set(), {}, {}
    phase_examples, first = {}, Counter()
    joint = Counter()
    for name in ('protocols', 'phase_protocols'):
        for r in rows(name):
            n, role = int(r.get('copies', 6)), r['schedule']
            q = r.get('target', 'flat')
            if role == 'reflection-fixed':
                q, role = 'reflection', 'fixed'
            key = n, q, role
            path = r['syndrome'][1:]
            assert (key, path) not in paths
            paths.add((key, path))
            assert len(path) == n-1 and int(r['denominator']) == 6**n
            prob = Fraction(int(r['mass']), 6**n)
            totals[key] += prob
            if n == 4 and role == 'adaptive':
                first[path[0]] += prob
                if r['accepted'] == '1':
                    joint[path[0]] += prob
            if n == 6 and role == 'adaptive' and q == 'flat':
                assert r['directions'].split('|')[:2] == [
                    '010101010101', '0000011020' if path[0] == '0' else '0000010102']
            if n == 4:
                switch = role == 'adaptive' and path[0] == '0'
                assert tuple(r['directions'].split('|')) == ('01010101', *choices[0 if switch else 1])
                good = (path[1] != '0' and path[2] != '0') if switch else (
                    path[0] != '0' and path[1] == '0')
                assert (r['accepted'] == '1') == good
                if good:
                    assert corrections[path] == r['correction'] and prob == Fraction(1, 16)
                    if role == 'adaptive':
                        actual[path] = r['correction']
            if r['accepted'] == '1':
                accepted[key] += prob
                mass[key][int(r['mass'])] += 1
                if q == 'xi' and (role, path) in [('fixed', '01010'), ('adaptive', '01000')]:
                    phase_examples[role] = (r['output_ray'], r['correction'])
                    assert path in tex and '(' + r['correction'] + ')' in tex
                if n == 6 and (role == 'fixed' or q == 'xi' and path == '01000'):
                    examples.setdefault(key, r['directions'])
    assert len(paths) == 2403 and len(totals) == len(accepted) == 13
    assert phase_examples == {'fixed': ('1,0 0,1 -3,-5', '1,2,1,0'),
                              'adaptive': ('3,0 0,3 -2,-1', '1,0,2,0')}
    assert [first[s] * 16 for s in '012'] == [6, 5, 5]
    assert [joint[s] * 16 for s in '012'] == [4, 3, 3]
    assert actual == corrections
    assert all(t == 1 and accepted[k] == optimum[k] for k, t in totals.items())
    assert mass[6, 'flat', 'fixed'] == {243: 54, 567: 12}
    assert mass[6, 'reflection', 'fixed'] == {243: 76, 972: 1}
    assert mass[6, 'flat', 'adaptive'] == {243: 166}
    assert mass[6, 'xi', 'adaptive'] == {567: 54}
    shown = ['|'.join(re.findall(r'\\texttt\{(\d+)\}', block)) for block in
             re.findall(r'\\\[(.*?)\\\]', tex, re.S) if r'\mid' in block and r'\texttt' in block]
    assert shown == [examples[6, 'flat', 'fixed'], examples[6, 'reflection', 'fixed'],
                     examples[6, 'xi', 'adaptive']]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    tex, tables = source_tables()
    records(tex, tables, weights(*tables[3:]))
    print('Paper 3 matches 15 Lean rows, 5 TeX tables and 13 schedules with 2,403 records.')
