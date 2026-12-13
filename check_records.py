"""Check stored records and diagnostics without invoking the Lean compiler."""
from pathlib import Path
import os,re,hashlib,subprocess,sys
from xml.etree import ElementTree
os.chdir(Path(__file__).resolve().parent)
def check(condition,msg):
    if not condition: raise SystemExit(msg)
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def verify(lines):
    seen=set()
    for digest,path in lines:
        check(path not in seen and sha(path)==digest,'Missing, changed or repeated input: '+path)
        seen.add(path)
    return seen
up=verify([line.split('\t') for line in Path('verification/upstream.tsv').read_text().splitlines()])
log=Path("verification/check.txt").read_text(encoding="utf-8")
statements=Path("verification/statements.txt").read_text(encoding="utf-8")
check(statements.strip() in log and log.endswith('PASS all checks\n'),'Incomplete audit log')
inputs=verify(re.findall(r'^([0-9a-f]{64})  (.+)$',log,re.M))
proofs=set(p.as_posix() for p in Path('Rainbow').glob('*.lean'))
new={p for p in proofs if p.endswith('105.lean')}
check(proofs-new=={p for p in up if p.startswith("Rainbow/")},'Unexpected upstream sources')
check(inputs==proofs|{'Rainbow.lean','Replay.lean','Audit.lean','verify.py','lean-toolchain',
                        'lakefile.toml','lake-manifest.json'},'Incomplete inputs')
names=re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(encoding='utf8'),re.M)
check(all("'"+n+"'" in statements for n in names),'Missing axiom output')
check('PASS kernel replay, 160 modules, 3345 declarations, 2724 theorem declarations' in log,
      'Missing kernel replay')
check(sha('PREDICTION.md')=='cf8feab727a2bcb42f0d2afb5ea24edcf0e64e94471f4ba35baf5a5cdb3c8908',
      'Prediction file changed')
test=subprocess.check_output([sys.executable,'experiments.py']).decode('utf-8').splitlines()
check(test==Path('verification/experiments.txt').read_text().splitlines(),'Diagnostics mismatch')
ElementTree.parse('comparison.svg')
print('PASS',len(up),'upstream files,',len(inputs),'verification inputs,',len(new),
      'new proof modules,',len(names),'named statements,',sum(n.startswith('Rainbow.Stem.') for n in names),'new')
print('PASS stored replay and diagnostics. Run verify.py to rebuild and replay.')
