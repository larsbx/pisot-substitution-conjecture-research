import Words
namespace Family
open Lean Grind OrderedRing
attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 4000000

def value (q : Q) (x : R) : R := (q.c:R) + (q.b:R)*x + (q.a:R)*x*x
def formQ (q : Q) (u v : R) : R :=
  (q.c:R)*(u*u) + (q.b:R)*(u*v) + (q.a:R)*(v*v)
theorem form_pos (q : Q) (u v : R) (hu : 0 < u) (hv : 0 < v)
    (hp : classify q = .pos) : 0 < formQ q u v := by
  unfold classify at hp
  split at hp
  · contradiction
  rename_i hn
  split at hp
  · rename_i h
    have f (a : Int) (b : R) (ha : 0 ≤ a) (hb : 0 < b) :
        0 ≤ (a:R)*b ∧ (0 < a → 0 < (a:R)*b) :=
      ⟨mul_nonneg (nonneg_intCast_of_nonneg _ ha) (by grind),
       fun h' => mul_pos (pos_intCast_of_pos _ h') hb⟩
    have h1 := f _ _ h.1 (mul_pos hu hu)
    have h2 := f _ _ h.2.1 (mul_pos hu hv)
    have h3 := f _ _ h.2.2 (mul_pos hv hv)
    have hh : 0 < q.c ∨ 0 < q.b ∨ 0 < q.a := by omega
    unfold formQ
    rcases hh with hh|hh|hh
    · have := h1.2 hh; grind
    · have := h2.2 hh; grind
    · have := h3.2 hh; grind
  · contradiction

theorem form_out (q : Q) (u v : R) (hu : 0 < u) (hv : 0 < v)
    (hp : classify q = .out) : formQ q u v ≤ 0 := by
  have h := (out_sign q).mp hp
  have f (a : Int) (b : R) (ha : a ≤ 0) (hb : 0 < b) : (a:R)*b ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (nonpos_intCast_of_nonpos _ ha) (by grind)
  have h1 := f _ _ h.1 (mul_pos hu hu)
  have h2 := f _ _ h.2.1 (mul_pos hu hv)
  have h3 := f _ _ h.2.2 (mul_pos hv hv)
  unfold formQ
  grind

def uWeight (k : Nat) (x : R) : R :=
  if k == 4 then 1 else ((lower k : R)+1) - (den:R)*x
def vWeight (k : Nat) (x : R) : R :=
  if k == 4 then x-4 else (den:R)*x - (lower k:R)
def Domain (k : Nat) (x : R) := 0 < uWeight k x ∧ 0 < vWeight k x

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem identity (k : Nat) (q : Q) (x : R) :
    formQ (coeff k q) (uWeight k x) (vWeight k x) =
      (if k == 4 then 1 else (den:R)*(den:R)) * value q x := by
  unfold formQ coeff uWeight vWeight value
  split <;> dsimp only <;> grind

theorem sign_correct {k : Nat} {x : R} (hd : Domain k x) (q : Q) :
    (classify (coeff k q) = .pos → 0 < value q x) ∧
    (classify (coeff k q) = .out → value q x ≤ 0) := by
  have hd' : (0:R) < (den:R) := pos_intCast_of_pos _ (by decide)
  have hs : (0:R) < (if k == 4 then 1 else (den:R)*(den:R)) := by
    split
    · exact zero_lt_one
    · exact mul_pos hd' hd'
  constructor
  · intro h
    have hh := form_pos _ _ _ hd.1 hd.2 h
    rw [identity] at hh
    have := mul_pos_iff.mp hh
    grind
  · intro h
    have hh := form_out _ _ _ hd.1 hd.2 h
    rw [identity] at hh
    by_cases hv : 0 < value q x
    · have := mul_pos hs hv; grind
    · grind

def Overlap (x : R) (p : P) := 0 < value (left p) x ∧ 0 < value (right p) x

theorem overlap_iff {k : Nat} {x : R} (hd : Domain k x) (p : P)
    (h : interior k p ≠ .unknown) :
    Overlap x p ↔ interior k p = .pos := by
  have hl := sign_correct hd (left p)
  have hr := sign_correct hd (right p)
  unfold Overlap
  unfold interior at h ⊢
  cases el : classify (coeff k (left p)) <;>
    cases er : classify (coeff k (right p)) <;> simp [el,er] at h ⊢ <;> grind
end Family
#print axioms Family.overlap_iff
