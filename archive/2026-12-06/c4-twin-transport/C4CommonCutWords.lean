import C4CommonCutRecurrence
import PscVerif.StrictSystemCore
import Mathlib.Data.Set.Finite.List

namespace Psc.C4CommonCutWords
open Function Set Matrix Polynomial Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerEvenTails
open Psc.C4ActualEigenphases Psc.C4IntervalWords Psc.C4CommonCutRecurrence
open Psc.Binomial Psc.Reduction
variable {S : LengthSubst (Fin 3)} (P : PisotData S)

include P in
/-- Actual lengths are rationally independent, not only the normalized
right eigenvector frequencies. -/
theorem length_independent (hi : Irreducible (incidenceQ S).charpoly) :
    LinearIndependent ℚ S.ℓ := by
  have hcount (w : List (Fin 3)) : (w.map S.ℓ).sum =
      ∑ j : Fin 3, (w.count j:ℝ)*S.ℓ j := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.count_cons,Nat.cast_add,add_mul]
      rw [Finset.sum_add_distrib,add_comm (S.ℓ a)]
      congr 1
      symm
      calc
        _ = ∑ x : Fin 3, if a=x then S.ℓ x else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : a=x <;> simp [h]
        _ = S.ℓ a := by simp
  let W := Submodule.span ℚ (range S.ℓ)
  have hm (i : Fin 3) : S.ℓ i ∈ W := Submodule.subset_span (mem_range_self i)
  have hβW (i : Fin 3) : S.β*S.ℓ i ∈ W := by
    rw [← S.eigen i,hcount]
    apply W.sum_mem
    intro j hj
    have hh := W.smul_mem ((S.σ i).count j : ℚ) (hm j)
    simpa [Rat.smul_def] using hh
  have hstable : ∀ x ∈ W, S.β*x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hβW i
    | zero => simp
    | add x y hx hy hx' hy' => simpa [mul_add] using W.add_mem hx' hy'
    | smul a x hx hx' =>
      have hh := W.smul_mem a hx'
      simpa [Rat.smul_def,mul_left_comm] using hh
  have hp := independent_powers hi (by simp [Matrix.charpoly_natDegree_eq_dim]) (expanding_root P)
  have hscaled : LinearIndependent ℚ (fun n : Fin 3 => S.β^n.val*S.ℓ 0) := by
    rw [Fintype.linearIndependent_iff] at hp ⊢
    intro q hq j
    have hq' : (∑ n : Fin 3, q n • S.β^n.val)*S.ℓ 0=0 := by
      rw [Finset.sum_mul]
      simpa [Rat.smul_def,mul_assoc] using hq
    exact hp q ((mul_eq_zero.mp hq').resolve_right (S.ℓ_pos 0).ne') j
  have hmem (n : ℕ) : S.β^n*S.ℓ 0 ∈ W := by
    induction n with
    | zero => simpa using hm 0
    | succ n ih => rw [pow_succ',mul_assoc]; exact hstable _ ih
  let g : Fin 3 → W := fun n => ⟨S.β^n.val*S.ℓ 0,hmem n.val⟩
  have hgi : LinearIndependent ℚ g := LinearIndependent.of_comp W.subtype hscaled
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (finite_range _)
  have hlow := hgi.fintype_card_le_finrank
  have hhigh : Module.finrank ℚ W ≤ Fintype.card (Fin 3) := finrank_range_le_card S.ℓ
  exact linearIndependent_iff_card_eq_finrank_span.mpr (le_antisymm hlow hhigh)

/-- Weighted length is the dot product with the literal letter counts. -/
theorem weighted_count_sum (w : List (Fin 3)) : (w.map S.ℓ).sum =
    ∑ j : Fin 3, (w.count j:ℝ)*S.ℓ j := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,Nat.cast_add,add_mul]
    rw [Finset.sum_add_distrib,add_comm (S.ℓ a)]
    congr 1
    symm
    calc
      _ = ∑ x : Fin 3, if a=x then S.ℓ x else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : a=x <;> simp [h]
      _ = S.ℓ a := by simp

theorem balanced_of_length_eq (hind : LinearIndependent ℚ S.ℓ)
    {u v : List (Fin 3)} (he : (u.map S.ℓ).sum=(v.map S.ℓ).sum) : Equiv1 u v := by
  rw [weighted_count_sum,weighted_count_sum] at he
  rw [Fintype.linearIndependent_iff] at hind
  let q (i : Fin 3) : ℚ := (u.count i : ℚ)-(v.count i:ℚ)
  have hz : ∑ i, q i • S.ℓ i=0 := by
    simp only [q,Rat.smul_def,Rat.cast_sub,Rat.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    linarith
  intro i
  have hh := hind q hz i
  change (u.count i:ℚ)-(v.count i:ℚ)=0 at hh
  exact_mod_cast sub_eq_zero.mp hh

/-- A proper prefix ends at an actual start cut inside the placed word. -/
theorem prefix_vertex {T : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (h : Reads T a b w) {k : ℕ} (hk : k<w.length) :
    ∃ c, (c,a+((w.take k).map S.ℓ).sum) ∈ T.1 := by
  have hn : w.drop k ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [List.length_drop] at hh
    omega
  obtain ⟨c,tail,he⟩ := List.exists_cons_of_ne_nil hn
  have hw : w=w.take k ++ c::tail := by
    rw [← he,List.take_append_drop]
  refine ⟨c,h.2 _ ?_⟩
  have hm : (c,a+((w.take k).map S.ℓ).sum) ∈ S.place (w.take k ++ c::tail) a := by
    rw [LengthSubst.place_append,List.mem_append]
    exact Or.inr (by simp [LengthSubst.place])
  rwa [← hw] at hm

theorem prefix_inside {T : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (h : Reads T a b w) {k : ℕ} (hk0 : 0<k) (hk : k<w.length) :
    a<a+((w.take k).map S.ℓ).sum ∧ a+((w.take k).map S.ℓ).sum<b := by
  have htn : w.take k ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [List.length_take,min_eq_left hk.le] at hh
    omega
  have hdn : w.drop k ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [List.length_drop] at hh
    omega
  have hs : ((w.take k).map S.ℓ).sum+((w.drop k).map S.ℓ).sum=(w.map S.ℓ).sum := by
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  exact ⟨by linarith [S.sum_pos htn],by linarith [S.sum_pos hdn,h.1]⟩

/-- A cut strictly inside a literal read interval is the endpoint of a
nonempty proper prefix on that track. -/
theorem cut_is_prefix {T : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (h : Reads T a b w) {x : ℝ} (ha : a<x) (hb : x<b)
    (hx : ∃ c, (c,x) ∈ T.1) :
    ∃ k : ℕ, 0<k ∧ k<w.length ∧ x=a+((w.take k).map S.ℓ).sum := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨p,hp,hpx⟩ := S.place_cover (w:=w) (x:=a) (z:=x) ⟨ha.le,h.1.symm ▸ hb⟩
  have he := (T.2.1 x).unique ⟨hc,by simp [LengthSubst.supp,S.ℓ_pos c]⟩ ⟨h.2 p hp,hpx⟩
  rw [← he] at hp
  obtain ⟨v,hv,hxv⟩ := place_prefix hp
  have hpre := (List.mem_inits _ _).mp hv
  have hvw := List.prefix_iff_eq_take.mp hpre
  have hle := hpre.length_le
  have hn : 0<v.length := by
    by_contra! h0
    have hv0 : v=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hv0] at hxv
    linarith
  have hlt : v.length<w.length := by
    by_contra! hn'
    have heq : v.length=w.length := by omega
    rw [heq,List.take_length] at hvw
    rw [hvw] at hxv
    change x=a+(w.map S.ℓ).sum at hxv
    linarith [h.1]
  exact ⟨v.length,hn,hlt,by simpa [← hvw] using hxv⟩

/-- A consecutive common-cut interval gives an irreducible balanced
word pair. Equal geometric lengths are used only with the proved
rational length independence. -/
theorem consecutive_isBlock (hind : LinearIndependent ℚ S.ℓ)
    {A B : LocalHull S} {a b : ℝ} {u v : List (Fin 3)}
    (hc : Consecutive A B a b) (hu : Reads A.toHull a b u) (hv : Reads B.toHull a b v) :
    IsBlock (u,v) := by
  have hbal := balanced_of_length_eq hind (u:=u) (v:=v) (by linarith [hu.1,hv.1])
  refine ⟨?_,hbal,fun k hk0 hk hprefix => ?_⟩
  · intro he
    have h := hu.1
    change u = [] at he
    simp [he] at h
    linarith [hc.1]
  · let x := a+((u.take k).map S.ℓ).sum
    have hlen : ((u.take k).map S.ℓ).sum=((v.take k).map S.ℓ).sum :=
      ((equiv1_iff_perm.mp hprefix).map S.ℓ).sum_eq
    have hkv : k<v.length := by rwa [← hbal.length_eq]
    have hx := prefix_inside hu hk0 hk
    apply hc.2.2.2 x hx.1 hx.2
    refine ⟨prefix_vertex hu hk,?_⟩
    dsimp [x]
    rw [hlen]
    exact prefix_vertex hv hkv

/-- Conversely an irreducible balanced pair on two tracks has no
common internal vertex between its read endpoints. -/
theorem no_internal_cut_of_isBlock (hind : LinearIndependent ℚ S.ℓ)
    {A B : LocalHull S} {a b : ℝ} {u v : List (Fin 3)}
    (hblock : IsBlock (u,v)) (hu : Reads A.toHull a b u) (hv : Reads B.toHull a b v)
    {x : ℝ} (ha : a<x) (hb : x<b) (hc : CommonCut A B x) : False := by
  obtain ⟨k,hk0,hk,hx⟩ := cut_is_prefix hu ha hb hc.1
  obtain ⟨j,hj0,hj,hy⟩ := cut_is_prefix hv ha hb hc.2
  have hbal := balanced_of_length_eq hind (u:=u.take k) (v:=v.take j) (by linarith)
  have he : k=j := by
    have hh := hbal.length_eq
    rw [List.length_take,List.length_take,min_eq_left hk.le,min_eq_left hj.le] at hh
    exact hh
  subst j
  exact hblock.2.2 k hk0 hk hbal

end Psc.C4CommonCutWords
