import json,tempfile,unittest
from pathlib import Path
from safe_monitor import validate,EXPECTED
class Coverage(unittest.TestCase):
    def setUp(self):
        d=tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path=Path(d.name)/"report.json"
        self.rows=[[n,dict(failureMode=None,**{k:dict(constInfo=dict(kind="theorem"),axioms=["propext"]) for k in ["targetInfo","solutionInfo"]})] for n in EXPECTED]
    def check(self):
        self.path.write_text(json.dumps(self.rows))
        return validate(self.path)
    def test_normal(self):self.assertEqual(set(self.check()),EXPECTED)
    def test_empty(self):
        self.rows=[]
        self.assertRaises(ValueError,self.check)
    def test_missing(self):
        self.rows.pop()
        self.assertRaises(ValueError,self.check)
    def test_duplicate(self):
        self.rows.append(self.rows[0])
        self.assertRaises(ValueError,self.check)
    def test_failure(self):
        self.rows[0][1]["failureMode"]="thmType"
        self.assertRaises(ValueError,self.check)
    def test_bad_axiom(self):
        self.rows[1][1]["solutionInfo"]["axioms"].append("forbidden")
        self.assertRaises(ValueError,self.check)
    def test_omitted_field(self):
        del self.rows[0][1]["failureMode"]
        self.assertRaises(ValueError,self.check)
    def test_wrong_kind(self):
        self.rows[0][1]["targetInfo"]["constInfo"]["kind"]="def"
        self.assertRaises(ValueError,self.check)
    def test_no_solution(self):
        self.rows[0][1]["solutionInfo"]=None
        self.assertRaises(ValueError,self.check)
    def test_timeout(self):
        import subprocess,sys
        from safe_monitor import run_logged
        with self.assertRaises(subprocess.TimeoutExpired):
            run_logged([sys.executable,'-c','import time;print("here", flush=True);time.sleep(20)'],
                       self.path.parent,'timeout',self.path.parent,timeout=1)
        samples=(self.path.parent/'timeout.jsonl').read_text().splitlines()
        self.assertIn('here',(self.path.parent/'timeout.log').read_text())
        self.assertNotEqual(json.loads(samples[-1])['exit'],0)
if __name__=="__main__":unittest.main()
