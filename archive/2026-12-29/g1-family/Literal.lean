import Proof
namespace Family

theorem slice_exact (l h : Lin) (q : P) {k : Nat} (hk : 4 ≤ k)
    (good : slice l h q ≠ .bad) :
    active k (slice l h q) ↔ occurs l h q.y k = true ∧ interior 4 q = .pos := by
  unfold slice at good ⊢
  dsimp only at good ⊢
  split
  next hno =>
    simp only [Bool.and_eq_true_iff, Bool.not_eq_true'] at hno
    have hh : occurs l h q.y k = false := by
      by_cases he : k = 4
      · subst k
        exact hno.1
      exact neverOccurs (by omega) hno.2
    simp [active,hh]
  next hno =>
    rw [ite_eq_right hno] at good
    cases e : interior 4 q with
    | unknown => simp [e] at good
    | out => simp [active]
    | pos =>
      have hp : persists l h q.y = true := by
        cases h1 : persists l h q.y <;> simp_all
      by_cases he : k = 4
      · subst k
        cases h4 : occurs l h q.y 4 <;> simp [active,hp]
      · have h5 : 5 ≤ k := by omega
        have hh := alwaysOccurs (k:=k) (by omega) hp
        cases h4 : occurs l h q.y 4 <;> simp [active,hp,hh,h5]

def inBlock (k : Nat) (u : Block) (i : Int) :=
  u.lo.atK k ≤ i ∧ i ≤ u.hi.atK k
def mkMark (u : Block) (i : Int) : Mark := ⟨u.a,u.x,i,0⟩
def move (k : Nat) (p : P) (u v : Mark) :=
  offset ⟨0,0,p.y+2*p.z,p.x+k*p.y+p.z,p.y⟩ u v

theorem block_bounds {a k : Nat} (hk : 4 ≤ k) (u : Block) (hu : u ∈ blocks a) :
    u.lo.atK k ≤ u.hi.atK k := by
  unfold blocks at hu
  split at hu
  · simp at hu
    subst u
    exact Int.le_refl _
  split at hu <;> simp at hu <;> rcases hu with rfl|rfl|rfl <;>
    simp [fixed, Lin.atK] <;> omega

theorem realizes {k : Nat} (hk : 4 ≤ k) (p : P) {u v : Block}
    (hu : u ∈ blocks p.a) (hv : v ∈ blocks p.b) (n : Int) :
    occurs (endpoint p u.lo v.hi) (endpoint p u.hi v.lo) n k = true ↔
      ∃ i j, inBlock k u i ∧ inBlock k v j ∧
        move k p (mkMark u i) (mkMark v j) = target p u v n := by
  have hd := difference_iff _ _ _ _ (n-(p.x+k*p.y+p.z)) (block_bounds hk u hu) (block_bounds hk v hv)
  simp only [occurs, decide_eq_true_eq, inBlock, move, offset, mkMark, target, P.mk.injEq]
  simp only [endpoint, Lin.atK, Int.sub_mul, Int.add_mul, Int.mul_comm p.y (k:Int)] at hd ⊢
  constructor
  · intro h
    obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := hd.mpr (by omega)
    exact ⟨i,j,⟨h1,h2⟩,⟨h3,h4⟩,trivial,trivial,trivial,by omega,by omega⟩
  · rintro ⟨i,j,⟨h1,h2⟩,⟨h3,h4⟩,_,_,_,h5,_⟩
    have := hd.mp ⟨i,j,h1,h2,h3,h4,by omega⟩
    omega

theorem out_sign (q : Q) : classify q = .out ↔ q.c ≤ 0 ∧ q.b ≤ 0 ∧ q.a ≤ 0 := by
  unfold classify
  split <;> simp_all
  split <;> simp_all

theorem window (p : P) (u v : Block)
    (low : classify (coeff 4 (left (target p u v (-3)))) = .out)
    (high : classify (coeff 4 (right (target p u v 3))) = .out)
    {n : Int} (hi : interior 4 (target p u v n) = .pos) : -2 ≤ n ∧ n ≤ 2 := by
  have h1 : classify (coeff 4 (left (target p u v n))) ≠ .out := by
    intro h
    unfold interior at hi
    rw [h] at hi
    split at hi <;> contradiction
  have h2 : classify (coeff 4 (right (target p u v n))) ≠ .out := by
    intro h
    unfold interior at hi
    rw [h] at hi
    split at hi <;> contradiction
  simp only [ne_eq, out_sign, coeff, left, right, target, margin, beq_self_eq_true, ite_true] at low high h1 h2
  have cut (c b a t : Int)
      (h : c + 4*b + 16*(-3+a) ≤ 0 ∧ b + 8*(-3+a) ≤ 0 ∧ -3+a ≤ 0)
      (e : ¬(c + 4*b + 16*(t+a) ≤ 0 ∧ b + 8*(t+a) ≤ 0 ∧ t+a ≤ 0)) : -2 ≤ t := by
    omega
  have hl := cut _ _ _ _ low h1
  have hh := cut _ _ _ _ high h2
  omega
end Family
