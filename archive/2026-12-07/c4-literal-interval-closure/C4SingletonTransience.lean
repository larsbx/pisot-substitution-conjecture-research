/- The joint-neighbor rectangle defect is transient even when some
raw images are singletons. Use positive expanding physical lengths,
not a recoding or an unproved power-transfer theorem. -/
import C4ActualLegalCollars

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4SingletonTransience
open Function Polynomial Module Set
open Psc.C4SpectrumCore Psc.C4CollaredSpectrum Psc.C4ActualLegalCollars
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst

variable {α : Type*} (S : LengthSubst α)

def RectAt (g : Triple α→ℚ) (a : α) : Prop :=
  ∀ l l' r r' : α,g (l,a,r)+g (l',a,r')=g (l,a,r')+g (l',a,r)

theorem rect_expanding_image (g : Triple α→ℚ) (a : α)
    (ha : 2≤(S.σ a).length) : RectAt (collarCo S.σ S.ne_nil g) a := by
  intro l l' r r'
  change decorSum g ((S.σ l).getLast (S.ne_nil l)) (S.σ a) ((S.σ r).head (S.ne_nil r))+
    decorSum g ((S.σ l').getLast (S.ne_nil l')) (S.σ a) ((S.σ r').head (S.ne_nil r'))=
    decorSum g ((S.σ l).getLast (S.ne_nil l)) (S.σ a) ((S.σ r').head (S.ne_nil r'))+
    decorSum g ((S.σ l').getLast (S.ne_nil l')) (S.σ a) ((S.σ r).head (S.ne_nil r))
  exact rectangle g _ _ _ _ _ ha

theorem rect_singleton (g : Triple α→ℚ) {a b : α}
    (ha : S.σ a=[b]) (hb : RectAt g b) :
    RectAt (collarCo S.σ S.ne_nil g) a := by
  intro l l' r r'
  change decorSum g ((S.σ l).getLast (S.ne_nil l)) (S.σ a) ((S.σ r).head (S.ne_nil r))+
    decorSum g ((S.σ l').getLast (S.ne_nil l')) (S.σ a) ((S.σ r').head (S.ne_nil r'))=
    decorSum g ((S.σ l).getLast (S.ne_nil l)) (S.σ a) ((S.σ r').head (S.ne_nil r'))+
    decorSum g ((S.σ l').getLast (S.ne_nil l')) (S.σ a) ((S.σ r).head (S.ne_nil r))
  simpa [ha,decorSum,decorate] using hb ((S.σ l).getLast (S.ne_nil l))
    ((S.σ l').getLast (S.ne_nil l')) ((S.σ r).head (S.ne_nil r)) ((S.σ r').head (S.ne_nil r'))

theorem singleton_length {a : α} (h : ¬ 2≤(S.σ a).length) :
    ∃ b,S.σ a=[b] := by
  cases he : S.σ a with
  | nil => exact False.elim (S.ne_nil a he)
  | cons b w =>
    cases w with
    | nil => exact ⟨b,rfl⟩
    | cons c w =>
      simp [he] at h

/-- If n hypothetical consecutive singleton steps would already
exceed the common length bound, their joint-neighbor defect has died
by n pullbacks. This uses the literal physical length eigen-equation. -/
theorem rect_after (L : ℝ) (hL : ∀ a,S.ℓ a≤L)
    (g : Triple α→ℚ) (n : ℕ) (a : α)
    (h : L<S.β^n*S.ℓ a) :
    RectAt (((collarCo S.σ S.ne_nil)^n) g) a := by
  induction n generalizing a with
  | zero =>
    simp at h
    exact False.elim (not_lt_of_ge (hL a) h)
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    by_cases ha : 2≤(S.σ a).length
    · exact rect_expanding_image S _ a ha
    · obtain ⟨b,hb⟩ := singleton_length S ha
      have hlen : S.ℓ b=S.β*S.ℓ a := by
        have he := S.eigen a
        rw [hb] at he
        simpa using he
      have hgt : L<S.β^n*S.ℓ b := by
        rw [hlen,← mul_assoc,← pow_succ]
        exact h
      exact rect_singleton S _ hb (ih b hgt)

variable [Nonempty α] [Fintype α] [DecidableEq α]

/-- A uniform finite horizon exists for all central letters in the
actual positive expanding length system. -/
theorem uniform_rect (hβ : 1<S.β) :
    ∃ N : ℕ,∀ g : Triple α→ℚ,∀ a : α,RectAt (((collarCo S.σ S.ne_nil)^N) g) a := by
  classical
  let L : ℝ := ∑ a : α,S.ℓ a
  have hL (a : α) : S.ℓ a≤L :=
    Finset.single_le_sum (f:=S.ℓ) (fun i _=>(S.ℓ_pos i).le) (Finset.mem_univ a)
  have hsmall (a : α) : ∃ n : ℕ,L<S.β^n*S.ℓ a := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L/S.ℓ a) hβ
    exact ⟨n,(div_lt_iff₀ (S.ℓ_pos a)).mp hn⟩
  choose n hn using hsmall
  let N : ℕ := ∑ a : α,n a
  refine ⟨N,fun g a=>rect_after S L hL g N a ?_⟩
  have hN : n a≤N := Finset.single_le_sum
    (f:=n) (fun i _=>Nat.zero_le _) (Finset.mem_univ a)
  have hp : S.β^(n a)≤S.β^N := pow_le_pow_right₀ hβ.le hN
  exact (hn a).trans_le (mul_le_mul_of_nonneg_right hp (S.ℓ_pos a).le)

/-- Rectangular cochains are exactly represented by the same additive
central and two seam channels. No geometric recoding is made. -/
theorem rect_lifts (g : Triple α→ℚ) (h : ∀ a,RectAt g a) :
    ∃ u : Aux α,liftCo u=g := by
  let z : α := Classical.choice inferInstance
  let p (a : α) : ℚ := g (z,a,z)
  let L (a : α×α) : ℚ := g (a.1,a.2,z)-p a.2
  let R (a : α×α) : ℚ := g (z,a.1,a.2)-p a.1
  refine ⟨(p,(L,R)),?_⟩
  funext c
  change p c.2.1+L (c.1,c.2.1)+R (c.2.1,c.2.2)=g c
  have he := h c.2.1 c.1 z c.2.2 z
  dsimp [L,R,p]
  rcases c with ⟨l,a,r⟩
  linarith

/-- The original single-step collar operator has the original
incidence roots and peripheral roots; singleton images only add a
finite zero exponent to the annihilator. -/
theorem collar_ann_original (hβ : 1<S.β) :
    ∃ m k N : ℕ,0<k ∧
      aeval (collarCo S.σ S.ne_nil)
        ((tileCo S.σ).charpoly*peripheral m k*X^N)=0 := by
  obtain ⟨m,k,hk,hp⟩ := aux_ann S.σ S.ne_nil
  obtain ⟨N,hN⟩ := uniform_rect S hβ
  refine ⟨m,k,N,hk,?_⟩
  apply LinearMap.ext
  intro g
  obtain ⟨u,hu⟩ := rect_lifts _ (hN g)
  rw [map_mul,map_pow,aeval_X,Module.End.mul_apply,← hu,
    ← eval_intertwine_apply liftCo (lift_intertwine S.σ S.ne_nil),hp]
  simp

section Ternary
open Psc.C4TensorSpectrum
variable (S₃ : LengthSubst (Fin 3))

theorem actual_original_root (hβ : 1<S₃.β) {L : Type} [Field L] [Algebra ℚ L] {z : L}
    (hz : aeval z (wordMatrix (legalWord S₃)).charpoly=0) :
    aeval z (wordMatrix S₃.σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1 := by
  obtain ⟨m,k,N,hk,hann⟩ := collar_ann_original S₃ hβ
  have ha := legal_ann (collaredWord S₃.σ S₃.ne_nil) (LegalTriple S₃)
    (fun _ hc _ hd=>legal_closed S₃ hc hd) hann
  have h := wordMatrix_ann_root (legalWord S₃) ha hz
  simp only [map_mul,map_pow,aeval_X] at h
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with hm|hm
    · exact Or.inl (by simpa [tileCo,wordPull_charpoly] using hm)
    · exact Or.inr (peripheral_root hk hm)
  · right; left
    by_contra hn
    exact pow_ne_zero N hn h

/-- Actual legal-collar coprimality, without the former minimum image
length or a powered-substitution transfer premise. -/
theorem actual_original_coprime (hβ : 1<S₃.β)
    (hi : Irreducible (wordMatrix S₃.σ).charpoly)
    (hn : 1 < |(wordMatrix S₃.σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (wordMatrix (legalWord S₃)).charpoly
      (tensorPower (wordMatrix S₃.σ) d).charpoly := by
  apply tensor_coprime (wordMatrix S₃.σ) hi hn _ ?_ d hd
  intro L _ _ z hz
  exact actual_original_root S₃ hβ hz
end Ternary

section Control
def stationaryWord (a : Bool) : List Bool := [a]

theorem stationary_collar_identity :
    collarCo stationaryWord (fun _=>by simp [stationaryWord])=1 := by
  apply LinearMap.ext
  intro g
  funext c
  rcases c with ⟨l,a,r⟩
  change ([(l,a,r)].map g).sum=g (l,a,r)
  simp

/-- The one-letter identity substitution has a persistent joint-neighbor
term. This refuses eventual rectangle factorization without expansion,
rather than purporting to refute its (peripheral) spectrum. -/
theorem stationary_mixed_control (n : ℕ) :
    ¬ RectAt (((collarCo stationaryWord (fun _=>by simp [stationaryWord]))^n)
      (fun c=>if c.1=c.2.2 then (1:ℚ) else 0)) false := by
  rw [stationary_collar_identity,one_pow]
  intro h
  have hh := h false true false true
  change (1:ℚ)+1=0+0 at hh
  norm_num at hh

end Control
end Psc.C4SingletonTransience
