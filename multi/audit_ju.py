"""Check the numerical specialization against Ju's published level.inc.

Only data are read. This does not reprove the spectral estimates that give
the rows their mathematical meaning.
"""
import hashlib
import json
from pathlib import Path
import sys
from bounds import costs, levels, require

raw=Path(sys.argv[1]).read_bytes().replace(b'\r\n', b'\n')
require(hashlib.sha256(raw).hexdigest() ==
        '24a52e4780dbfcee38e58d9665a2bffde391fffcdc5fc141a994701dfedb311e')
data=raw.decode('ascii').split('const Rule source[]={')[1].split('};')[0]
rows=json.loads('['+data.replace('{','[').replace('}',']')+']')[199:201]
for slope,price,small,fees,table in rows:
    require((slope,price,small)==(-19511,45866,0))
    require(fees[:3]==[840075,858141,917711])
    require(min(table[0][0][1:3])>=price-20930)
    require(min(table[j][0][0] for j in (1,2))>=0)
for j in (1,2):
    for i in (1,2,3):
        for m in range(1,121):
            loss=sum(r[1]-r[4][i][j][m] for r in rows)
            allowed=costs[0] if i<3 else costs[max(t for t,v in enumerate(levels) if v<=m)]
            require(loss<=allowed)
print('Ju rows 199 and 200 (zero-based): both placements and all costs passed.')

