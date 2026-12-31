import NativeRealization
import SourceFirst

/-! Additive observation lift of the existing native triangular moves.
The retention of step count and restriction to the positive cyclic triad
are explicit model choices, NOT consequences of an undifferentiated unit. -/
namespace ROVGRID.DimensionClosure
open ROVGRID.NativeRealization (Relative relativeMoves advance addRelative)

inductive Step where
  | a | b | c
  deriving DecidableEq, Repr

def move : Step → Relative
  | .a => (1,0)
  | .b => (0,1)
  | .c => (-1,-1)

theorem native_triad : ([Step.a, Step.b, Step.c].map move) =
    relativeMoves.take ROVGRID.SourceFirst.AAA := by decide

theorem native_selection (A : Int) (ha : 0 < A)
    (h : ROVGRID.SourceFirst.psi A = 0) : A = 3 := by
  have e := (ROVGRID.SourceFirst.source_selection A ha).mp h
  simpa [ROVGRID.SourceFirst.threeI, ROVGRID.SourceFirst.AAA,
    ROVGRID.SourceFirst.pair, ROVGRID.SourceFirst.unit] using e

abbrev Count := Nat × Nat × Nat
abbrev Obs := Int × Int × Int

def count : List Step → Count
  | [] => (0,0,0)
  | .a::xs => let p := count xs; (p.1+1,p.2.1,p.2.2)
  | .b::xs => let p := count xs; (p.1,p.2.1+1,p.2.2)
  | .c::xs => let p := count xs; (p.1,p.2.1,p.2.2+1)

def encodeZ (p : Obs) : Obs :=
  (p.1+p.2.1+p.2.2,p.1-p.2.2,p.2.1-p.2.2)

def liftCount (p : Count) : Obs := (p.1,p.2.1,p.2.2)
def encode (p : Count) : Obs := encodeZ (liftCount p)

def read : List Step → Obs
  | [] => (0,0,0)
  | s::xs => let r := read xs; (r.1+1,(move s).1+r.2.1,(move s).2+r.2.2)

theorem read_eq_encode (xs : List Step) : read xs = encode (count xs) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases s <;> simp [read,count,ih,encode,encodeZ,liftCount,move] <;> omega

theorem read_length (xs : List Step) : (read xs).1 = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp [read,ih]

theorem read_displacement (xs : List Step) (p : Relative) :
    advance p (xs.map move) = (p.1+(read xs).2.1,p.2+(read xs).2.2) := by
  induction xs generalizing p with
  | nil => simp [advance,read]
  | cons s xs ih =>
    change advance (addRelative p (move s)) (xs.map move) = _
    rw [ih]
    simp [addRelative,read] <;> omega

theorem encodeZ_injective : Function.Injective encodeZ := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp [encodeZ] at h
  have h1 : a=d := by omega
  have h2 : b=e := by omega
  have h3 : c=f := by omega
  simp [h1,h2,h3]

theorem encode_injective : Function.Injective encode := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have e' : liftCount (a,b,c) = liftCount (d,e,f) := encodeZ_injective h
  have ha := congrArg Prod.fst e'
  have hb := congrArg (fun p : Obs => p.2.1) e'
  have hc := congrArg (fun p : Obs => p.2.2) e'
  simp [liftCount] at ha hb hc
  have h1 : a=d := by omega
  have h2 : b=e := by omega
  have h3 : c=f := by omega
  simp [h1,h2,h3]

def addCount (p q : Count) : Count :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def addObs (p q : Obs) : Obs :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)

theorem encode_add (p q : Count) :
    encode (addCount p q) = addObs (encode p) (encode q) := by
  simp [encode,encodeZ,liftCount,addCount,addObs] <;> omega

theorem count_append (xs ys : List Step) :
    count (xs ++ ys) = addCount (count xs) (count ys) := by
  induction xs with
  | nil => simp [count,addCount]
  | cons s xs ih => cases s <;> simp [count,ih,addCount] <;> omega

theorem read_append (xs ys : List Step) :
    read (xs ++ ys) = addObs (read xs) (read ys) := by
  rw [read_eq_encode, count_append, encode_add, read_eq_encode, read_eq_encode]

theorem count_replicate_a (n : Nat) : count (List.replicate n Step.a) = (n,0,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,count,ih]
theorem count_replicate_b (n : Nat) : count (List.replicate n Step.b) = (0,n,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,count,ih]
theorem count_replicate_c (n : Nat) : count (List.replicate n Step.c) = (0,0,n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,count,ih]

def word (p : Count) : List Step :=
  List.replicate p.1 Step.a ++ List.replicate p.2.1 Step.b ++ List.replicate p.2.2 Step.c

theorem count_word (p : Count) : count (word p) = p := by
  rcases p with ⟨a,b,c⟩
  simp [word,count_append,count_replicate_a,count_replicate_b,count_replicate_c,addCount]

theorem path_fiber (xs ys : List Step) :
    read xs = read ys ↔ count xs = count ys := by
  rw [read_eq_encode, read_eq_encode]
  exact ⟨fun h => encode_injective h, congrArg encode⟩

theorem generated_image (v : Obs) :
    (∃ xs, read xs=v) ↔ ∃ p : Count, encode p=v := by
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨count xs,(read_eq_encode xs).symm.trans h⟩
  · rintro ⟨p,h⟩
    exact ⟨word p,by rw [read_eq_encode,count_word,h]⟩

-- Explicit integral reconstruction: the threefold image has this inverse.
def recover3 (v : Obs) : Obs :=
  (v.1+2*v.2.1-v.2.2,v.1-v.2.1+2*v.2.2,v.1-v.2.1-v.2.2)
def scale3 (v : Obs) : Obs := (3*v.1,3*v.2.1,3*v.2.2)

theorem recover3_encodeZ (p : Obs) : recover3 (encodeZ p) = scale3 p := by
  simp [recover3,encodeZ,scale3] <;> omega
theorem encodeZ_recover3 (v : Obs) : encodeZ (recover3 v) = scale3 v := by
  simp [recover3,encodeZ,scale3] <;> omega

def rotate (v : Obs) : Obs := (v.1,-v.2.2,v.2.1-v.2.2)
def cycle : Step → Step
  | .a => .b
  | .b => .c
  | .c => .a

theorem rotate_period (v : Obs) : rotate (rotate (rotate v)) = v := by
  rcases v with ⟨n,x,y⟩
  simp [rotate] <;> omega

theorem rotate_read (xs : List Step) : read (xs.map cycle) = rotate (read xs) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => cases s <;> simp [read,cycle,move,rotate,ih] <;> omega

def F (v : Obs) : Int := v.2.1

theorem F_add (p q : Obs) : F (addObs p q) = F p + F q := rfl
theorem F_distinguishes : F (read [.a]) ≠ F (rotate (read [.a])) := by decide

theorem noncancellation (p : Count) (h : encode p = (0,0,0)) : p = (0,0,0) := by
  exact encode_injective (h.trans (show encode (0,0,0) = (0,0,0) by rfl).symm)

-- The old displacement alone loses precisely the information needed here.
theorem displacement_only_control :
    advance (0,0) ([Step.a,Step.b,Step.c].map move) =
      advance (0,0) ([] : List Relative) ∧
    read [Step.a,Step.b,Step.c] ≠ read [] := by decide

-- All six native moves do not admit the same free-three-path conclusion.
theorem full_six_control :
    advance (0,0) [(1,0),(-1,0)] = advance (0,0) [(0,1),(0,-1)] ∧
    ([(1,0),(-1,0)] : List Relative).length = [(0,1),(0,-1)].length ∧
    ([(1,0),(-1,0)] : List Relative) ≠ [(0,1),(0,-1)] := by decide

#print axioms native_selection
#print axioms native_triad
#print axioms read_eq_encode
#print axioms read_length
#print axioms read_displacement
#print axioms encodeZ_injective
#print axioms encode_injective
#print axioms encode_add
#print axioms count_append
#print axioms read_append
#print axioms count_word
#print axioms path_fiber
#print axioms generated_image
#print axioms recover3_encodeZ
#print axioms encodeZ_recover3
#print axioms rotate_period
#print axioms rotate_read
#print axioms F_add
#print axioms F_distinguishes
#print axioms noncancellation
#print axioms displacement_only_control
#print axioms full_six_control
end ROVGRID.DimensionClosure
