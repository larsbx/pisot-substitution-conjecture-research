/- Every expanding literal strict system has a nonempty closed
   subsystem whose two words occur in genuine supertiles.
   No arbitrary illegal seam is promoted to an actual raw tiling. -/
import C4PartitionSeams
import C4FinalForkBinding
import PscVerif.PeriodicPartnerHullPatches

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4LegalStrictRestriction

open Function Set Polynomial Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerEvenTails
open Psc.PeriodicPartnerLocalTopology
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4CollaredSpectrum Psc.C4PoweredStrictCofactor
open Psc.C4LiteralTrackPlacement Psc.C4LiteralTrackLegality
open Psc.C4FinalPeriodicFork Psc.C4FinalForkBinding Psc.C4PartitionSeams
open Psc.C4RankTwoAnchor Psc.C4StrictAssembly Psc.CoincidenceRank

/-- Literal word legality, as an infix of one genuine supertile. -/
def WordLegal (S : LengthSubst (Fin 3)) (w : List (Fin 3)) : Prop :=
  ∃ a n, w <:+: S.iterWord n a

variable (S : LengthSubst (Fin 3))

theorem wordLegal_infix {w v : List (Fin 3)} (hv : WordLegal S v) (hw : w <:+: v) :
    WordLegal S w := by
  obtain ⟨a,n,hv'⟩ := hv
  exact ⟨a,n,hw.trans hv'⟩

theorem wordLegal_subst {w : List (Fin 3)} (hw : WordLegal S w) :
    WordLegal S (w.flatMap S.σ) := by
  obtain ⟨a,n,h⟩ := hw
  refine ⟨a,n+1,?_⟩
  have he : S.iterWord (n+1) a=(S.iterWord n a).flatMap S.σ := by
    rw [LengthSubst.iterWord,Function.iterate_succ_apply',← LengthSubst.iterWord]
  rw [he]
  exact h.flatMap S.σ

/-- Convert a symbolic infix to the actual placed supertile seed. -/
theorem wordLegal_seed {w : List (Fin 3)} (hw : WordLegal S w) :
    seedLegal S w := by
  obtain ⟨a,n,p,s,he⟩ := hw
  let x := (p.map S.ℓ).sum
  refine ⟨a,n,x,?_⟩
  intro q hq
  have hi : (q.1,q.2+x) ∈ S.place w x := by
    have ha := S.place_add w 0 x
    rw [zero_add] at ha
    rw [ha,List.mem_map]
    exact ⟨q,hq,rfl⟩
  rw [S.supertile_eq_place]
  change (q.1,q.2+x) ∈ S.place (S.iterWord n a) 0
  rw [← he, LengthSubst.place_append, List.mem_append,
    LengthSubst.place_append,List.mem_append]
  exact Or.inl (Or.inr (by simpa only [zero_add,x] using hi))

/-- Legal in a power implies legal in the base, at the correct
supertile exponent and identical physical placement. -/
theorem seed_of_power_wordLegal (P : ℕ) {w : List (Fin 3)}
    (hw : WordLegal (S.pow P) w) : seedLegal S w := by
  obtain ⟨a,n,x,h⟩ := wordLegal_seed (S.pow P) hw
  refine ⟨a,P*n,x,?_⟩
  intro q hq
  rw [← Psc.C4PoweredTrackFibre.supertile_pow S P n a]
  exact h q (by simpa only [place_pow] using hq)

/-- Every literal zero-return child of a legal pair stays legal. -/
theorem legal_child {C : Finset (List (Fin 3) × List (Fin 3))}
    (h : StrictSystem S.σ C) {p q : List (Fin 3) × List (Fin 3)}
    (hp : p∈C) (hq : q ∈ red (subst S.σ p.1) (subst S.σ p.2))
    (ht : WordLegal S p.1) (hb : WordLegal S p.2) :
    WordLegal S q.1 ∧ WordLegal S q.2 := by
  have hbal := equiv1_subst S.σ (h.isBlock p hp).2.1
  have htop := List.infix_of_mem_flatten (List.mem_map_of_mem (f:=Prod.fst) hq)
  have hbottom := List.infix_of_mem_flatten (List.mem_map_of_mem (f:=Prod.snd) hq)
  change q.1 <:+: ((red (subst S.σ p.1) (subst S.σ p.2)).map Prod.fst).flatten at htop
  change q.2 <:+: ((red (subst S.σ p.1) (subst S.σ p.2)).map Prod.snd).flatten at hbottom
  rw [red_top hbal.length_eq] at htop
  rw [red_bot hbal.length_eq] at hbottom
  exact ⟨wordLegal_infix S (wordLegal_subst S ht) htop,
    wordLegal_infix S (wordLegal_subst S hb) hbottom⟩

/-- Literal track concatenation commutes with every iterate. -/
theorem flatMap_semiconj {A B : Type*}
    (f : B→List A) (d : B→List B) (s : A→List A)
    (h : ∀ c,(d c).flatMap f=(f c).flatMap s) :
    Semiconj (fun w : List B => w.flatMap f) (fun w=>w.flatMap d)
      (fun w=>w.flatMap s) := by
  intro w
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.flatMap_cons,List.flatMap_append,h]
    change (w.flatMap d).flatMap f=(w.flatMap f).flatMap s at ih
    rw [ih]

section Carrier
variable {C : Finset (List (Fin 3) × List (Fin 3))}
variable (h : StrictSystem S.σ C)
local notation "D" => carrier S h

theorem descendant_top (n : ℕ) (c : StateSet C) :
    ((D).iterWord n c).flatMap topWord=(topWord c).flatMap (S.iterWord n) := by
  have he := (flatMap_semiconj topWord (D).σ S.σ
    (Psc.C4StrictLiteralBinding.child_top h)).iterate_right n [c]
  change ((D).iterWord n c).flatMap topWord =
    (fun w=>w.flatMap S.σ)^[n] ([c].flatMap topWord) at he
  simp only [List.flatMap_singleton] at he
  rwa [← flatMap_iterWord (L:=S)] at he

theorem descendant_bottom (n : ℕ) (c : StateSet C) :
    ((D).iterWord n c).flatMap bottomWord=(bottomWord c).flatMap (S.iterWord n) := by
  have he := (flatMap_semiconj bottomWord (D).σ S.σ
    (Psc.C4StrictLiteralBinding.child_bottom h)).iterate_right n [c]
  change ((D).iterWord n c).flatMap bottomWord =
    (fun w=>w.flatMap S.σ)^[n] ([c].flatMap bottomWord) at he
  simp only [List.flatMap_singleton] at he
  rwa [← flatMap_iterWord (L:=S)] at he

/-- Positive expansion and a finite alphabet force arbitrarily many
literal descendant block occurrences. No growth of distinct state
names, no strong-connectivity or numerical cutoff premise. -/
theorem descendants_long (hβ : 1<S.β) (c : StateSet C) (K : ℕ) :
    ∃ n : ℕ,K<((D).iterWord n c).length := by
  classical
  let B : ℝ := (∑ a : StateSet C,(D).ℓ a)+1
  have hB : ∀ a : StateSet C,(D).ℓ a≤B := by
    intro a
    change (D).ℓ a ≤ (∑ a : StateSet C,(D).ℓ a)+1
    have he := Finset.single_le_sum (f:=fun a : StateSet C=>(D).ℓ a)
      (fun a _=>((D).ℓ_pos a).le) (Finset.mem_univ a)
    linarith
  have hBpos : 0<B := by linarith [hB c,(D).ℓ_pos c]
  have hsum (w : List (StateSet C)) :
      (w.map (D).ℓ).sum≤(w.length:ℝ)*B := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith [hB a]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((K:ℝ)*B/(D).ℓ c)
    (show 1<(D).β from hβ)
  have hlarge := (div_lt_iff₀ ((D).ℓ_pos c)).mp hn
  refine ⟨n,?_⟩
  by_contra! hsmall
  have hle : (((D).iterWord n c).length:ℝ)≤K := by exact_mod_cast hsmall
  have he := hsum ((D).iterWord n c)
  have hlen := sum_iterate (L:=D) n [c]
  change (((D).iterWord n c).map (D).ℓ).sum=(D).β^n*([c].map (D).ℓ).sum at hlen
  simp only [List.map_singleton,List.sum_singleton] at hlen
  rw [hlen] at he
  have hle' := mul_le_mul_of_nonneg_right hle hBpos.le
  linarith

include h in
/-- A long descendant stream has a block contained in a single
inflated parent image on both tracks. Its words are actual legal
infixes rather than unchecked cross-parent seams. -/
theorem exists_legal_state (hβ : 1<S.β) :
    ∃ c : StateSet C,WordLegal S (topWord c) ∧ WordLegal S (bottomWord c) := by
  obtain ⟨p,hp⟩ := h.nonempty
  let c : StateSet C := ⟨p,hp⟩
  obtain ⟨n,hn⟩ := descendants_long S h hβ c
    ((topWord c).length+(bottomWord c).length+2)
  let cs := (D).iterWord n c
  let ys := (topWord c).map (S.iterWord n)
  let zs := (bottomWord c).map (S.iterWord n)
  obtain ⟨q,_,ht,hb⟩ := exists_two_good cs topWord bottomWord ys zs
    (descendant_top S h n c) (descendant_bottom S h n c)
    (fun a=>(h.isBlock a a.property).2.1.length_eq)
    (fun a=>List.length_pos_iff_ne_nil.mpr (h.isBlock a a.property).1)
    (by simpa only [ys,zs,cs,List.length_map] using hn)
  obtain ⟨y,hy,ht'⟩ := ht
  obtain ⟨z,hz,hb'⟩ := hb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨q,⟨a,n,ht'⟩,⟨b,n,hb'⟩⟩

include h in
/-- Filter only by actual legal words. Nonemptiness is proved by
seam charging; closure follows from literal child concatenation. -/
theorem legal_strict_subsystem (hβ : 1<S.β) :
    ∃ C' : Finset (List (Fin 3) × List (Fin 3)),C'⊆C ∧ StrictSystem S.σ C' ∧
      ∀ p∈C',WordLegal S p.1 ∧ WordLegal S p.2 := by
  classical
  let C' := C.filter (fun p=>WordLegal S p.1 ∧ WordLegal S p.2)
  obtain ⟨c,hc1,hc2⟩ := exists_legal_state S h hβ
  have hc : c.val∈C' := Finset.mem_filter.mpr ⟨c.property,hc1,hc2⟩
  refine ⟨C',Finset.filter_subset _ _,?_,?_⟩
  · refine ⟨⟨c.val,hc⟩,?_,?_,?_⟩
    · intro p hp
      exact h.isBlock p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact h.noncoincident p (Finset.mem_filter.mp hp).1
    · intro p hp q hq
      obtain ⟨hp',ha,hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h.closed p hp' q hq,legal_child S h hp' hq ha hb⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

end Carrier

/-- The fully constructive periodic fork interface for the bare
strict system. Legality is derived, so no additional word or pair
realization premise is required. The actual raw period is P*n. -/
theorem periodic_fork_of_strict (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (P : ℕ) {C : Finset (List (Fin 3) × List (Fin 3))}
    (h : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hP : 0<P) (hβ : 1<S.β) (hn : 1< |(wordMatrix S.σ).det|) :
    ∃ n : ℕ, 0<n ∧ ∃ A B E : S.Hull, B≠E ∧
      (inflateH^[P*n]) A=A ∧ (inflateH^[P*n]) B=B ∧ (inflateH^[P*n]) E=E ∧
      RawStable S data hR A B ∧ RawStable S data hR A E := by
  obtain ⟨C',_,h',hwords⟩ := legal_strict_subsystem (S.pow P) h
    (show 1<(S.pow P).β from one_lt_pow₀ hβ hP.ne')
  exact final_periodic_fork S P h' hi
    (fun c=>seed_of_power_wordLegal S P (hwords c.val c.property).1)
    (fun c=>seed_of_power_wordLegal S P (hwords c.val c.property).2)
    data hR hP hβ hn

/-- The legal subsystem, literal first defect, same-power count,
pair recovery and exact stable relation supply the archived fork. -/
theorem stable_fork_of_strict (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (P : ℕ) {C : Finset (List (Fin 3) × List (Fin 3))}
    (h : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hP : 0<P) (hβ : 1<S.β) (hn : 1< |(wordMatrix S.σ).det|) :
    StableFork data hR := by
  obtain ⟨_,_,A,B,E,hne,_,_,_,hAB,hAE⟩ :=
    periodic_fork_of_strict S data hR P h hi hP hβ hn
  refine ⟨⟨A⟩,⟨B⟩,⟨E⟩,(rawStable_iff_stableRel S data hR A B).mp hAB,
    (rawStable_iff_stableRel S data hR A E).mp hAE,?_⟩
  exact fun he=>hne (congrArg LocalHull.toHull he)

theorem pow_one_words : (S.pow 1).σ=S.σ := by
  funext a
  simp [LengthSubst.pow,LengthSubst.iterWord]

/-- The precise hfork argument of the existing C4StrictAssembly. -/
theorem base_stable_fork (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hβ : 1<S.β) (hn : 1< |(wordMatrix S.σ).det|) :
    ∀ C,StrictSystem S.σ C → StableFork data hR := by
  intro C h
  have h' : StrictSystem (S.pow 1).σ C := by simpa only [pow_one_words S] using h
  have hi' : Irreducible (wordMatrix (S.pow 1).σ).charpoly := by
    simpa only [pow_one_words S] using hi
  exact stable_fork_of_strict S data hR 1 h' hi' (by decide) hβ hn

/-- The earlier assembly now needs no separate abstract strict-fork
or legal-seed premise. Stable uniqueness remains explicit. -/
theorem no_strict_of_stable_unique (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hβ : 1<S.β) (hn : 1< |(wordMatrix S.σ).det|)
    (hu : UniquePartner (StableRel data hR)) :
    ∀ C,¬StrictSystem S.σ C :=
  no_strict_of_fork data hR hu (base_stable_fork S data hR hi hβ hn)

end Psc.C4LegalStrictRestriction
