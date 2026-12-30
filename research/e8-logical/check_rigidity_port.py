#!/usr/bin/env python3
"""Only exact name qualification and parser disambiguation of Codex source."""
import hashlib, pathlib, subprocess
root=pathlib.Path(__file__).resolve().parents[2]
original=subprocess.check_output(["git","show","b14145056f668acd81842378b31648a1d708859b:research/e8-logical/Rigidity.lean"],cwd=root)
assert hashlib.sha256(original).hexdigest()=="c359489aa5b1762e9098426644603ea0e00e8cde03834f126fed7beae24e5cf8"
s=original.decode()
changes=[
  [
    "[CommRing R]",
    "[Lean.Grind.CommRing R]"
  ],
  [
    "[OrderedRing R]",
    "[Lean.Grind.OrderedRing R]"
  ],
  [
    "∃ m : Int, 0<m ∧ P m ∧ ∀ r, 0<r → P r → m≤r",
    "∃ (m : Int), (0 < m) ∧ P m ∧ (∀ (r : Int), (0 < r) → P r → m ≤ r)"
  ],
  [
    "∃ r : Int, 0<r ∧ P r ∧ r<n",
    "∃ (r : Int), (0 < r) ∧ P r ∧ r < n"
  ],
  [
    "by_cases lt : r<n",
    "by_cases lt : r < n"
  ],
  [
    "∃ m : Int, 0<m ∧ m%2=1 ∧ (∀ u, P u ↔ ∃ b, u=m*b) ∧\n      (∀ r, 0<r → P r → m≤r)",
    "∃ (m : Int), (0 < m) ∧ (m % 2 = 1) ∧ (∀ (u : Int), P u ↔ ∃ (b : Int), u = m*b) ∧\n      (∀ (r : Int), (0 < r) → P r → m ≤ r)"
  ],
  [
    "∃ a : Nat, 0<(a:Int) ∧ P a",
    "∃ (a : Nat), (0 < (a : Int)) ∧ P a"
  ],
  [
    "by_cases h : 0<t",
    "by_cases h : 0 < t"
  ],
  [
    "by_cases h : 0<u%m",
    "by_cases h : 0 < u % m"
  ],
  [
    "∃ m : Int, 0<m ∧ m%2=1 ∧\n      (∀ i t, proj M i t ↔ ∃ b, t=m*b) ∧\n      (∀ r, 0<r → proj M 0 r → m≤r)",
    "∃ (m : Int), (0 < m) ∧ (m % 2 = 1) ∧\n      (∀ (i : Addr) (t : Int), proj M i t ↔ ∃ (b : Int), t = m*b) ∧\n      (∀ (r : Int), (0 < r) → proj M 0 r → m ≤ r)"
  ]
]
for a,b in changes:
    assert s.count(a)==1,a
    s=s.replace(a,b)
assert s.encode()==(root/"research/e8-logical/Rigidity.lean").read_bytes(),"Unapproved change to Codex port"
print("EXACT_CODEX_RIGIDITY_PORT PASS")
