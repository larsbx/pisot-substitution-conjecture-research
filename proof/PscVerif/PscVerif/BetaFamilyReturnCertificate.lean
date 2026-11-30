import PscVerif.BetaFamilyConditional
import PscVerif.BetaFamilyReturns

/-!
# Return-closed certificates for every `k ≥ 1`

The hypothesis `ReturnCertificate` of `PscVerif.BetaFamilyConditional` is discharged. The
certificate `G` of `PscVerif.BetaFamilyAllK` is extended by the seven candidate pairs
`(0 y, y 0)`, `y ∈ cand k` (`retPairs`). Every return word of `0` in `w` is a candidate
(`occurs_mem_cand`), and each candidate pair is irreducible (`split_return`), so `G ++ retPairs k`
contains the factors of every return pair by construction. What has to be checked is that the
images of the seven pairs factor into `G`, and that the pairs reach a coincidence:

* `k ≥ 5`: once, symbolically, by the engine of `PscVerif.BetaFamilyUniform` (`checkPair`);
* `k = 2, 3, 4` and `k = 1`: by kernel evaluation against the fixed certificates.

Result: `returnCertificate_pos k : 1 ≤ k → ∃ G, ReturnCertificate k G`, and
`xi_transcendental_klosw`: KLOSW Lemma 8 and Theorem 9 (as typed in
`PscVerif.BetaFamilyConditional`) imply that `ξ_{k,m}` is transcendental for `k ≥ 1`, `m ≥ 4`.

Source decision: `docs/beta-klosw-conditional-2026-11-30.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyReturnCertificate

open Psc.BetaFamilyBalancedPairs
open Psc.BetaFamilyConditional (ReturnCertificate IsReturn Lemma8 Theorem9 Echoing)
open Psc.BetaFamilyReturns (cand occurs_mem_cand split_return bal_rotate)

/-- The candidate return pairs `(0 y, y 0)`. -/
def retPairs (k : Nat) : List (W × W) := (cand k).map fun y => ([0] ++ y, y ++ [0])

theorem letters_cand (k : Nat) : ∀ y ∈ cand k, Letters y := by
  intro y hy a ha
  simp only [cand, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at ha <;> omega

/-- **Extension.** A certificate plus pairs whose images factor into it and that reach a
coincidence is return-closed, once it contains the candidate return pairs. -/
theorem extend {k : Nat} {seed : W × W} {G : List (W × W)} (hG : Certificate k seed G)
    (hc : ∀ e ∈ retPairs k, ∀ c ∈ children k e, c ∈ G) (hr : ∀ e ∈ retPairs k, Reach k e) :
    ReturnCertificate k (G ++ retPairs k) where
  closed := by
    intro p hp c hcp
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ (hG.closed p hp c hcp)
    · exact List.mem_append_left _ (hc p hp c hcp)
  lifted := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hG.lifted p hp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
      have hl := letters_cand k y hy
      have h1 : Letters ([0] ++ y) := by
        intro a ha; rcases List.mem_append.1 ha with ha | ha
        · simp at ha; omega
        · exact hl a ha
      have h2 : Letters (y ++ [0]) := by
        intro a ha; rcases List.mem_append.1 ha with ha | ha
        · exact hl a ha
        · simp at ha; omega
      have hb := img_bal k h1 h2 (bal_rotate y)
      exact split_flatten (img k _, img k _)
        (length_eq_of_bal (letters_img k _) (letters_img k _) hb) (letters_img k _)
        (letters_img k _) hb
  balanced := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hG.balanced p hp
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
      exact bal_rotate y
  coincidence := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hG.coincidence p hp
    · exact hr p hp
  returns := by
    intro y hy c hcs
    rw [split_return y hy.1, List.mem_singleton] at hcs
    subst hcs
    exact List.mem_append_right _ (List.mem_map.2 ⟨y, occurs_mem_cand k y hy.1 hy.2, rfl⟩)

/-! ## Fixed `k`: kernel evaluation -/

/-- Every candidate pair's image factors into `G`, nonemptily. -/
def retB (k : Nat) (G : List (W × W)) : Bool :=
  (retPairs k).all fun e => !(children k e).isEmpty && (children k e).all G.contains

theorem extend_of_retB {k : Nat} {seed : W × W} {G : List (W × W)} (hG : Certificate k seed G)
    (h : retB k G = true) : ReturnCertificate k (G ++ retPairs k) := by
  simp only [retB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.contains_iff_mem] at h
  refine extend hG (fun e he c hc => (h e he).2 c hc) (fun e he => ?_)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (h e he).1
  exact Reach.step hc (hG.coincidence c ((h e he).2 c hc))

theorem ret2 : retB 2 Data.cert2 = true := by decide +kernel
theorem ret3 : retB 3 Data.cert3 = true := by decide +kernel
theorem ret4 : retB 4 Data.cert4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ret1 : retB 1 K1.cert1 = true := by decide +kernel

/-! ## `k ≥ 5`: the symbolic engine -/

open Psc.BetaFamilySymbolic (Tok one instL tokBeqL_eq)
open Psc.BetaFamilyUniform (famS fam instP checkPair checkPair_spec children_run allInL_sound
  hasCoinL_sound)

/-- The candidate return pairs, symbolically (`1^k` is `one`). -/
def retS : List (List Tok × List Tok) :=
  [([.l 0], [.l 0]), ([.l 0, .l 1], [.l 1, .l 0]), ([.l 0, .l 1, .l 1], [.l 1, .l 1, .l 0]),
   ([.l 0, .l 1, .l 1, .l 1], [.l 1, .l 1, .l 1, .l 0]), ([.l 0, one, .l 2], [one, .l 2, .l 0]),
   ([.l 0, one, .l 2, .l 1], [one, .l 2, .l 1, .l 0]),
   ([.l 0, one, .l 2, .l 1, .l 1], [one, .l 2, .l 1, .l 1, .l 0])]

theorem retS_check : retS.all checkPair = true := by decide +kernel

theorem retPairs_eq (k : Nat) : retPairs k = retS.map (instP k) := by
  simp [retPairs, retS, cand, instP, one, Psc.BetaFamilySymbolic.inst_r,
    Psc.BetaFamilySymbolic.rpt_single]

theorem extend_uniform (k : Nat) (hk : 5 ≤ k) :
    ReturnCertificate k (fam k ++ retPairs k) := by
  have hall : ∀ p ∈ retS, checkPair p = true := by
    have := retS_check; simpa [List.all_eq_true] using this
  refine extend (Psc.BetaFamilyUniform.certificate_uniform k hk) (fun e he c hc => ?_)
    (fun e he => ?_)
  · rw [retPairs_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨o, hr, hin, _⟩ := checkPair_spec (hall p hp)
    rw [(children_run k hk hr).1] at hc
    exact allInL_sound k hk o hin c hc
  · rw [retPairs_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨o, hr, _, hco⟩ := checkPair_spec (hall p hp)
    rcases hco with he | he
    · apply Reach.coin
      simp [instP, tokBeqL_eq _ _ he]
    · obtain ⟨d, hd, hde⟩ := hasCoinL_sound k hk o he
      exact Reach.step (by rw [(children_run k hk hr).1]; exact hd) (Reach.coin hde)

/-! ## Control: the seed-only certificate is not return-closed -/

/-- `111` is a return word of `0` for `k = 2`: `0 1 1 1 0` sits at position 26 of `σ_2⁴(0)`. -/
theorem isReturn_111 : IsReturn 2 [1, 1, 1] := by
  refine ⟨by decide, 26, fun j hj => ?_⟩
  have e : (img 2 (img 2 [0])).take 31 =
      [0,1,1,2,1,0,1,1,2,0,1,1,2,0,0,1,1,0,1,1,2,0,1,1,2,0,0,1,1,1,0] := by decide
  have h := congrArg (fun l => l[26 + j]?) (pref_eq 2 31 (by decide))
  simp only [e, List.getElem?_map, Psc.BetaFamilyFixedWord.pref, List.getElem?_ofFn] at h
  have hj5 : j < 5 := by simpa using hj
  interval_cases j <;> simp_all

/-- **Control.** The seed-only certificate for `k = 2` misses the return pair `(0111, 1110)`, so
it is not return-closed: the correction of 2026-11-30 is needed. -/
theorem seedOnly_not_returnClosed : ¬ ReturnCertificate 2 Data.cert2 := fun h =>
  absurd (h.returns [1, 1, 1] isReturn_111 ([0, 1, 1, 1], [1, 1, 1, 0])
    (by rw [split_return _ (by decide)]; simp)) (by decide)

/-! ## Every `k ≥ 1` -/

/-- **The return hypothesis of KLOSW Lemma 8 holds for every `k ≥ 1`.** -/
theorem returnCertificate_pos (k : Nat) (hk : 1 ≤ k) : ∃ G, ReturnCertificate k G := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | rfl | rfl | h5
  · exact ⟨_, extend_of_retB K1.certificate1 ret1⟩
  · exact ⟨_, extend_of_retB Data.certificate2 ret2⟩
  · exact ⟨_, extend_of_retB Data.certificate3 ret3⟩
  · exact ⟨_, extend_of_retB Data.certificate4 ret4⟩
  · exact ⟨_, extend_uniform k h5⟩

/-- **`ξ_{k,m}` is transcendental, given KLOSW Lemma 8 and Theorem 9.** For every `k ≥ 1`,
`m ≥ 4` and metallic base, with the two external results as typed in
`PscVerif.BetaFamilyConditional` and no other hypothesis. -/
theorem xi_transcendental_klosw (h8 : Lemma8 fun _ u => Echoing u)
    (h9 : Theorem9 fun _ u => Echoing u) (k m : ℕ) (hk : 1 ≤ k) (hm : 4 ≤ m)
    (B : Psc.BetaMetallicUnique.Base m) : Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B) :=
  Psc.BetaFamilyConditional.xi_transcendental h8 h9 k m hk hm B (returnCertificate_pos k hk)

end Psc.BetaFamilyReturnCertificate
