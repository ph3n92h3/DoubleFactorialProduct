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

def lean_row(row):
    """Retain the two placements, the column at 2 and both unit allowances."""
    slope,price,small,fees,table=row
    columns=['⟨'+str(t[1])+', '+str(t[2])+'⟩' for t in table[1:]]
    require(all(len(t[j])==121 for t in table for j in (1,2)))
    fields=[str(slope),str(price),str(fees[:3]),str(table[0][0][:3]),*columns,
            '⟨'+str(table[1][0][0])+', '+str(table[2][0][0])+'⟩']
    return '⟨'+',\n  '.join(fields)+'⟩'


if '--lean' in sys.argv[2:] or '--specialize' in sys.argv[2:]:
    # No numerical columns are vendored. Keep the transient input next to
    # the local build and remove it when the checker exits.
    from tempfile import TemporaryDirectory
    import subprocess
    root=Path(__file__).resolve().parents[1]
    source="""import JuCheck
namespace DoubleFactorial.Odd.Ju
set_option maxRecDepth 8192
set_option maxHeartbeats 0
-- Values extracted from the user-supplied level.inc, rows 199 and 200.
"""+'\n'.join(f'def row{n} : Row := {lean_row(row)}' for n,row in enumerate(rows,199))+"""
theorem localColumns : valid row199 row200 = true := by decide +kernel
#print axioms localColumns
end DoubleFactorial.Odd.Ju
"""
    specialize = '--specialize' in sys.argv[2:]
    if specialize:
        linked = '--two-factor' in sys.argv[2:]
        module = 'upstream.HickersonBridge' if linked else 'upstream.JuFinish'
        source=source.replace('import JuCheck','import ' + module).replace(
            'end DoubleFactorial.Odd.Ju',"""
theorem publishedEstimate (rows : SpectralRows row199 row200) : AnalyticEstimate :=
  analyticOfRows localColumns rows
theorem publishedClassification (rows : SpectralRows row199 row200) : Classification :=
  classifyOfRows localColumns rows
#print axioms publishedEstimate
#print axioms publishedClassification
end DoubleFactorial.Odd.Ju""")
        if linked:
            source += """
namespace DoubleFactorial
theorem publishedTwo (rows : Odd.Ju.SpectralRows Odd.Ju.row199 Odd.Ju.row200)
    {a b c : Nat} (ord : a ≤ b) : df c = df a * df b ↔ Families a b c :=
  twoOfRows Odd.Ju.localColumns rows ord
#check publishedTwo
#print axioms publishedTwo
end DoubleFactorial
"""
    else:
        subprocess.run(['lake','build','JuCheck'],cwd=root,check=True)
    with TemporaryDirectory(dir=root/'.lake') as tmp:
        path=Path(tmp)/'JuColumns.lean'
        path.write_text(source,'utf8')
        cmd = ['lean','-j','1'] if specialize else ['lake','env','lean']
        subprocess.run([*cmd,str(path)],cwd=root,check=True)
