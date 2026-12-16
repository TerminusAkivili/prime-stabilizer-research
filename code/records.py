"""Common table writer. With no option the saved bytes are verified."""
import csv, io, sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not disable assertions.")
DATA=Path(__file__).resolve().parents[1]/"data"

def record(name, header, rows):
    fp=io.StringIO()
    out=csv.writer(fp,lineterminator='\n')
    out.writerow(header.split())
    n=0
    for row in rows:
        assert len(row)==len(header.split())
        out.writerow(row)
        n+=1
    path=DATA/(name+".csv")
    b=fp.getvalue().encode('utf-8')
    if '--write' in sys.argv:
        path.write_bytes(b)
    assert b==path.read_bytes(), name+" mismatch"
    print(name,n,"rows checked")

