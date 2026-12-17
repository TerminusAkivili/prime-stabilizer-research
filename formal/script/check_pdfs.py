"""Rebuild the six TeX documents and compare the pages with the release.

Requires Tectonic and PyMuPDF. Run with Python assertions enabled.
This script uses temporary directories and does not edit the sources.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import re
import shutil
import subprocess
import sys

import pymupdf


ROOT = Path(__file__).resolve().parents[2]
KEYS = ('prime', 'composite', 'strange', 'seven', 'field', 'deterministic')


def compare(key, record):
    source = ROOT / 'manuscripts' / key
    paper = ROOT / record['paper']
    assert sha256(paper.read_bytes()).hexdigest() == record['sha256']
    text = (source / 'body.tex').read_text()
    labels = re.findall(r'\\label\{([^}]+)\}', text)
    refs = re.findall(r'\\(?:eq)?ref\{([^}]+)\}', text)
    bib = re.findall(r'\\bibitem\{([^}]+)\}', text)
    cites = re.findall(r'\\cite(?:\[[^\]]+\])?\{([^}]+)\}', text)
    assert len(labels) == len(set(labels)) and set(refs) <= set(labels)
    assert len(refs) == int(record['links'])
    assert len(bib) == len(set(bib)) == int(record['bibliography'])
    assert {k for values in cites for k in values.split(',')} == set(bib)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / key
        shutil.copytree(source, path, ignore=shutil.ignore_patterns('*.pdf', '*.aux', '*.log'))
        subprocess.run(['tectonic', '--keep-logs', 'main.tex'], cwd=path, check=True)
        log = (path / 'main.log').read_text()
        warnings = [line for line in log.splitlines() if re.search(
            r'overfull|underfull|undefined|multiply defined|missing character|'
            r'duplicate destination|rerun to get|warning:', line, re.I)]
        assert not warnings, (key, warnings)
        with pymupdf.open(paper) as a, pymupdf.open(path / 'main.pdf') as b:
            assert len(a) == len(b) == int(record['pages'])
            assert a.metadata['author'] == b.metadata['author'] == 'zhong, xun zhe'
            for index, (p, q) in enumerate(zip(a, b), 1):
                assert p.rect.width == 612 and p.rect.height == 792
                t = p.get_text()
                assert len(t) > 120 and '??' not in t and t == q.get_text(), (key, index, 'text')
                assert (p.get_pixmap(dpi=144, alpha=False).samples ==
                        q.get_pixmap(dpi=144, alpha=False).samples), (key, index, 'raster')
                for link in p.get_links():
                    if 'uri' in link:
                        assert link['uri'].startswith('https://')
                    if 'page' in link:
                        assert 0 <= link['page'] < len(a)
            print(f'{key} matches on {len(a)} pages.', flush=True)
            return len(a)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without -O so that assertions are enabled.')
    with (ROOT / 'checks/manuscripts.csv').open(newline='') as f:
        records = list(csv.DictReader(f))
    assert len(records) == len(KEYS)
    total = sum(compare(key, record) for key, record in zip(KEYS, records))
    assert total == 75
    print(f'All {total} pages match in extracted text and at 144 dpi.')
