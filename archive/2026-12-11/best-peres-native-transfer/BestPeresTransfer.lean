/-
# Conditional native constructive transfer of the Best–Peres estimate

The external estimate is an explicit hypothesis on literal tagged
nonmatches, not a new axiom or a spectral theorem imported into PscVerif.
The output uses the existing actual seedPackets and WholeStep relations.
-/
import PscVerif.BHBoundedFactors
import Batteries.Tactic.OpenPrivate
import PscVerif.OccurrenceMass
import PscVerif.QuantifierInterface
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Psc.BestPeresTransfer

open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceFinite
open Psc.OccurrenceAncestry Psc.OccurrenceInverse Psc.OccurrenceMass
open Psc.BHFiniteReachability Psc.BHBoundedFactors Psc.QuantifierInterface
open Matrix
open scoped BigOperators

/-- Original indexed occurrence tag, including its physical proper-prefix
start.  Labels alone are not tags. -/
def tileTag (ℓ : Fin 3 → ℝ) (w : Word) (i : Fin w.length) : Fin 3 × ℝ :=
  (w[i.val], physicalLength ℓ (w.take i.val))

noncomputable def unmatched (ℓ : Fin 3 → ℝ) (u v : Word) : Finset (Fin u.length) := by
  classical
  exact Finset.univ.filter (fun i => ¬ ∃ j : Fin v.length, tileTag ℓ u i = tileTag ℓ v j)

noncomputable def unmatchedCount (ℓ : Fin 3 → ℝ) (u v : Word) : ℕ :=
  (unmatched ℓ u v).card

/-- The external quantitative input at the actual native tagged count,
including the factor two in the source's edge norm estimate.  The
constant is fixed before the depth and no spectral input is included. -/
def BestPeresEstimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (T : WordPair) : Prop :=
  ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε < 1 ∧ ∀ k : ℕ,
    2 * (unmatchedCount ℓ ((subst s)^[k] T.1) ((subst s)^[k] T.2) : ℝ) ≤
      C * β ^ ((1 - ε) * (k : ℝ))

/-- The quantitative estimate gives a strictly smaller geometric rate in
the ordinary natural-power form used in the mass contradiction. -/
theorem estimate_rate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hβ : 1 < β) (T : WordPair) (h : BestPeresEstimate s ℓ β T) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < β ∧ ∀ k : ℕ,
      2 * (unmatchedCount ℓ ((subst s)^[k] T.1) ((subst s)^[k] T.2) : ℝ) ≤ C * γ ^ k := by
  obtain ⟨C, ε, hC, he, _, hbound⟩ := h
  let γ : ℝ := β ^ (1 - ε)
  have hb : 0 < β := zero_lt_one.trans hβ
  have hg : 0 < γ := Real.rpow_pos_of_pos hb _
  have hglt : γ < β := by
    calc
      γ < β ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hβ (by linarith)
      _ = β := Real.rpow_one _
  refine ⟨C, γ, hC, hg, hglt, ?_⟩
  intro k
  have hk := hbound k
  rw [Real.rpow_mul_natCast hb.le] at hk
  exact hk

/-- Clipped mass of the indexed top occurrence in the displayed window. -/
noncomputable def clipAt (ℓ : Fin 3 → ℝ) (u : Word) (a b : ℝ)
    (i : Fin u.length) : ℝ :=
  intervalMass a b (physicalLength ℓ (u.take i.val))
    (physicalLength ℓ (u.take i.val) + ℓ u[i.val])

theorem clipAt_le_length (ℓ : Fin 3 → ℝ) (hpos : ∀ a, 0 ≤ ℓ a)
    (u : Word) (a b : ℝ) (i : Fin u.length) :
    clipAt ℓ u a b i ≤ ℓ u[i.val] := by
  unfold clipAt intervalMass
  apply max_le (hpos _)
  have h₁ := min_le_right b (physicalLength ℓ (u.take i.val) + ℓ u[i.val])
  have h₂ := le_max_right a (physicalLength ℓ (u.take i.val))
  linarith

/-- If no matched top occurrence carries positive clipped mass, the
entire contained window is bounded by the unmatched count times the
maximum allowed tile length.  This sum counts actual positions. -/
theorem window_mass_le_unmatched (ℓ : Fin 3 → ℝ) (hpos : ∀ a, 0 ≤ ℓ a)
    (u v : Word) (a b L : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ physicalLength ℓ u) (hL : ∀ c, ℓ c ≤ L)
    (hnone : ∀ (i : Fin u.length) (j : Fin v.length),
      tileTag ℓ u i = tileTag ℓ v j → clipAt ℓ u a b i = 0) :
    b - a ≤ L * (unmatchedCount ℓ u v : ℝ) := by
  classical
  have hwindow : intervalMass a b 0 (physicalLength ℓ u) = b - a := by
    unfold intervalMass
    rw [min_eq_left hb, max_eq_left ha, max_eq_right (sub_nonneg.mpr hab)]
  have hsum := sum_intervalMass_word ℓ hpos u a b 0 hab
  simp only [zero_add] at hsum
  rw [hwindow] at hsum
  change (∑ i : Fin u.length, clipAt ℓ u a b i) = b - a at hsum
  calc
    b - a = ∑ i : Fin u.length, clipAt ℓ u a b i := hsum.symm
    _ = ∑ i ∈ unmatched ℓ u v, clipAt ℓ u a b i := by
      unfold unmatched
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ∃ j : Fin v.length, tileTag ℓ u i = tileTag ℓ v j
      · obtain ⟨j, hj⟩ := h
        simp [show ∃ j : Fin v.length, tileTag ℓ u i = tileTag ℓ v j from ⟨j, hj⟩,
          hnone i j hj]
      · simp [h]
    _ ≤ ∑ i ∈ unmatched ℓ u v, L := by
      apply Finset.sum_le_sum
      intro i _
      exact (clipAt_le_length ℓ hpos u a b i).trans (hL _)
    _ = L * (unmatchedCount ℓ u v : ℝ) := by
      simp [unmatchedCount, nsmul_eq_mul, mul_comm]

/-- A matched tag with positive clipped mass contains a common point
strictly inside the window and both actual tiles. -/
theorem matched_point (ℓ : Fin 3 → ℝ) (u v : Word) (a b : ℝ)
    (i : Fin u.length) (j : Fin v.length) (htag : tileTag ℓ u i = tileTag ℓ v j)
    (hclip : 0 < clipAt ℓ u a b i) :
    ∃ z : ℝ, a < z ∧ z < b ∧
      physicalLength ℓ (markAt u i).before < z ∧
      z < physicalLength ℓ (markAt u i).before + ℓ (markAt u i).letter ∧
      physicalLength ℓ (markAt v j).before < z ∧
      z < physicalLength ℓ (markAt v j).before + ℓ (markAt v j).letter := by
  have hs : physicalLength ℓ (u.take i.val) = physicalLength ℓ (v.take j.val) :=
    congrArg Prod.snd htag
  have hl : u[i.val] = v[j.val] := congrArg Prod.fst htag
  unfold clipAt intervalMass at hclip
  rw [lt_max_iff] at hclip
  simp only [lt_self_iff_false, false_or, sub_pos] at hclip
  obtain ⟨z, hlo, hhi⟩ := exists_between hclip
  obtain ⟨hza, hzt⟩ := max_lt_iff.mp hlo
  obtain ⟨hzb, hze⟩ := lt_min_iff.mp hhi
  refine ⟨z, hza, hzb, ?_, ?_, ?_, ?_⟩
  · exact hzt
  · exact hze
  · change physicalLength ℓ (v.take j.val) < z
    rwa [← hs]
  · change z < physicalLength ℓ (v.take j.val) + ℓ v[j.val]
    rwa [← hs, ← hl]

/-- The native irreducible-incidence length dictionary upgrades equal
physical prefixes and equal labels to an integral diagonal packet. -/
theorem tag_diagonal (ℓ : Fin 3 → ℝ) (u v : Word)
    (hprefix : ∀ x y : Word, physicalLength ℓ x = physicalLength ℓ y → Equiv1 x y)
    (i : Fin u.length) (j : Fin v.length) (htag : tileTag ℓ u i = tileTag ℓ v j) :
    (MarkedPair.mk (u,v) (markAt u i) (markAt v j)).packet.Diagonal := by
  have hs : physicalLength ℓ (u.take i.val) = physicalLength ℓ (v.take j.val) :=
    congrArg Prod.snd htag
  have hl : u[i.val] = v[j.val] := congrArg Prod.fst htag
  exact ⟨hl, sub_eq_zero.mpr (parikhZ_eq_of_equiv1 (hprefix _ _ hs))⟩

/- Reuse the pinned canonical whole-word scaled-point lemma. Its proof is
private in BHBoundedFactors; this isolated adapter uses the actual
declaration rather than rebuilding or weakening the ancestry relation. -/
open private path_at_scaled_point from PscVerif.BHBoundedFactors

/-- At a depth whose unmatched mass cannot fill the scaled strict window,
there exists a composable path of literal original occurrences to an
equal-letter, zero-integral-offset target. -/
theorem whole_diagonal_of_window (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 0 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hprefix : ∀ u v : Word, physicalLength ℓ u = physicalLength ℓ v → Equiv1 u v)
    (m : MarkedPair) (x y L : ℝ) (hxy : x < y)
    (ht : physicalLength ℓ m.top.before < x)
    (hb : physicalLength ℓ m.bottom.before < x)
    (ht' : y < physicalLength ℓ m.top.before + ℓ m.top.letter)
    (hb' : y < physicalLength ℓ m.bottom.before + ℓ m.bottom.letter)
    (hL : ∀ c, ℓ c ≤ L) (n : ℕ)
    (hsmall : L * (unmatchedCount ℓ ((subst s)^[n] m.words.1)
      ((subst s)^[n] m.words.2) : ℝ) < β ^ n * (y - x)) :
    ∃ m', Relation.ReflTransGen (WholeStep s ℓ) m m' ∧ m'.packet.Diagonal := by
  classical
  by_contra hnone
  let u := (subst s)^[n] m.words.1
  let v := (subst s)^[n] m.words.2
  have hnonneg : ∀ a, 0 ≤ ℓ a := fun a => (hpos a).le
  have hpow : 0 < β ^ n := pow_pos hβ n
  have hleft : 0 ≤ β ^ n * x := mul_nonneg hpow.le
    ((physicalLength_nonneg ℓ hnonneg _).trans ht.le)
  have hright : β ^ n * y ≤ physicalLength ℓ u := by
    change β ^ n * y ≤ physicalLength ℓ ((subst s)^[n] m.words.1)
    rw [physicalLength_iterate s ℓ β hscale]
    exact mul_le_mul_of_nonneg_left (ht'.le.trans (mark_prefix_bounds ℓ hnonneg m.top).2) hpow.le
  have hnone' : ∀ (i : Fin u.length) (j : Fin v.length),
      tileTag ℓ u i = tileTag ℓ v j → clipAt ℓ u (β^n*x) (β^n*y) i = 0 := by
    intro i j htag
    by_contra hn
    have hc : 0 < clipAt ℓ u (β^n*x) (β^n*y) i :=
      lt_of_le_of_ne (intervalMass_nonneg _ _ _ _) (Ne.symm hn)
    obtain ⟨z, hzlo, hzhi, htl, htr, hbl, hbr⟩ :=
      matched_point ℓ u v (β^n*x) (β^n*y) i j htag hc
    let point := z / β ^ n
    have hp₁ : x < point := (lt_div_iff₀ hpow).2 (by simpa only [mul_comm x] using hzlo)
    have hp₂ : point < y := (div_lt_iff₀ hpow).2 (by simpa only [mul_comm y] using hzhi)
    have hpoint : β ^ n * point = z := by
      change β ^ n * (z / β ^ n) = z
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpow)]
    let target : MarkedPair := ⟨(u,v), markAt u i, markAt v j⟩
    have hpath : Relation.ReflTransGen (WholeStep s ℓ) m target := by
      exact path_at_scaled_point s ℓ β hpos hβ hscale m n (markAt u i) (markAt v j)
        point ⟨ht.trans hp₁, hp₂.trans ht'⟩ ⟨hb.trans hp₁, hp₂.trans hb'⟩
        ⟨by rw [hpoint]; exact htl, by rw [hpoint]; exact htr⟩
        ⟨by rw [hpoint]; exact hbl, by rw [hpoint]; exact hbr⟩
    exact hnone ⟨target, hpath, tag_diagonal ℓ u v hprefix i j htag⟩
  have hmass := window_mass_le_unmatched ℓ hnonneg u v (β^n*x) (β^n*y) L
    hleft (mul_le_mul_of_nonneg_left hxy.le hpow.le) hright hL hnone'
  change L * (unmatchedCount ℓ u v : ℝ) < β ^ n * (y - x) at hsmall
  nlinarith only [hmass, hsmall]

/-- Quantitative late-depth inequality: the factor γ/β is strictly smaller
than one, even when the actual source overlap first appears at depth k. -/
theorem late_window_bound (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hβ : 1 < β) (T : WordPair) (h : BestPeresEstimate s ℓ β T)
    (k : ℕ) (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ n : ℕ, L * (unmatchedCount ℓ ((subst s)^[n] ((subst s)^[k] T.1))
      ((subst s)^[n] ((subst s)^[k] T.2)) : ℝ) < β ^ n * δ := by
  obtain ⟨C, γ, _, hg, hglt, hcount⟩ := estimate_rate s ℓ β hβ T h
  have hratio : 1 < β / γ := (lt_div_iff₀ hg).2 (by simpa using hglt)
  have hden : 0 < 2 * δ := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L*C*γ^k/(2*δ)) hratio
  have hlarge := (div_lt_iff₀ hden).1 hn
  rw [div_pow] at hlarge
  have hlarge' := mul_lt_mul_of_pos_right hlarge (pow_pos hg n)
  have heq : (β^n/γ^n) * (2*δ) * γ^n = β^n * (2*δ) := by
    field_simp
  rw [heq] at hlarge'
  have hc := hcount (n+k)
  simp only [Function.iterate_add_apply, pow_add] at hc
  have hm := mul_le_mul_of_nonneg_left hc hL
  refine ⟨n, ?_⟩
  nlinarith only [hlarge', hm]

/-- Actual marks of an arbitrarily late seed occurrence give a literal
whole-word path, not merely a graph-label witness. -/
theorem whole_target_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hprefix : ∀ u v : Word, physicalLength ℓ u = physicalLength ℓ v → Equiv1 u v)
    (T : WordPair) (h : BestPeresEstimate s ℓ β T) (k : ℕ)
    (top : Mark ((subst s)^[k] T.1)) (bot : Mark ((subst s)^[k] T.2))
    (hover : (MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot).Overlaps ℓ) :
    ∃ m', Relation.ReflTransGen (WholeStep s ℓ)
      (MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot) m' ∧
      m'.packet.Diagonal := by
  let m : MarkedPair := ⟨(((subst s)^[k] T.1), ((subst s)^[k] T.2)), top, bot⟩
  obtain ⟨x, hxt, htx, hxb, hbx⟩ := hover
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min htx hbx)
  let L := ℓ 0 + ℓ 1 + ℓ 2
  have hL : ∀ c, ℓ c ≤ L := by
    intro c
    fin_cases c <;> dsimp [L] <;> linarith [hpos 0, hpos 1, hpos 2]
  have hL0 : 0 ≤ L := (hpos 0).le.trans (hL 0)
  obtain ⟨n, hn⟩ := late_window_bound s ℓ β hβ T h k L (y-x) hL0 (sub_pos.mpr hxy)
  exact whole_diagonal_of_window s ℓ β hpos (zero_lt_one.trans hβ) hscale hprefix
    m x y L hxy hxt hxb (lt_min_iff.mp hy).1 (lt_min_iff.mp hy).2 hL n hn

/-- The only physical-to-integral equality premise follows from the actual
irreducible rational incidence and its Perron row. -/
theorem prefixes_of_incidence (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ) :
    ∀ u v : Word, physicalLength ℓ u = physicalLength ℓ v → Equiv1 u v := by
  have hzero : ℓ ≠ 0 := by
    intro hz
    have hp := hpos 0
    simp [hz] at hp
  intro u v huv
  exact (physicalLength_eq_iff _ hM ℓ β hℓ hzero u v).mp huv

/-- All actual strict seed packets are productive at the literal diagonal
target. Neither unitness nor a finite graph carrier is assumed. -/
theorem seed_packets_diagonal_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (h : BestPeresEstimate s ℓ β T) :
    ∀ p ∈ seedPackets s ℓ T, ∃ q, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal := by
  rintro _ ⟨k, top, bot, hover, rfl⟩
  obtain ⟨m', hp, hd⟩ := whole_target_of_estimate s ℓ β hpos hβ hscale
    (prefixes_of_incidence s ℓ β hpos hM hℓ) T h k top bot hover
  exact ⟨m'.packet, hp.lift MarkedPair.packet (fun _ _ hstep => hstep.packet), hd⟩

def packetGraph (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) : ChildGraph Packet where
  child := InteriorStep s ℓ
  target := Packet.Diagonal

/-- The exact AE quantifier for the canonical actual seed domain. -/
theorem seed_hereditarily_productive_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (h : BestPeresEstimate s ℓ β T) (p : Packet)
    (hp : p ∈ seedPackets s ℓ T) :
    (packetGraph s ℓ).HereditarilyProductive p := by
  intro q hreach
  have hreach' : Relation.ReflTransGen (InteriorStep s ℓ) p q := hreach
  have hq : q ∈ seedPackets s ℓ T := by
    induction hreach' with
    | refl => exact hp
    | tail _ hstep ih => exact seedPackets_closed ih hstep
  exact seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ T h q hq

/-- A supplied finite actual seed carrier yields finite balanced-pair
termination with coincidence by the canonical finite-cover consumer.
The finiteness claim is deliberately separate. -/
theorem terminates_of_finite_seed_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (hT : IsBlock T) (h : BestPeresEstimate s ℓ β T)
    (hfin : (seedPackets s ℓ T).Finite) : Psc.StrictSystem.TerminatesWithCoincidence s T := by
  classical
  refine terminates_of_closed_diagonal_cover s ℓ β hpos (zero_lt_one.trans hβ) hscale
    T hT hfin.toFinset ?_ ?_ ?_
  · intro top bot hover
    exact hfin.mem_toFinset.mpr ⟨0, top, bot, hover, rfl⟩
  · intro p hp q hstep
    exact hfin.mem_toFinset.mpr (seedPackets_closed (hfin.mem_toFinset.mp hp) hstep)
  · intro p hp
    exact seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ T h p
      (hfin.mem_toFinset.mp hp)

/-! Concrete controls: repeated labels at different positions still have
different tags; equal starts with different labels are not a match; an
interval boundary alone contributes zero mass. -/
theorem repeated_label_tag_control :
    tileTag (fun _ => 1) ([0,0] : Word) ⟨0, by decide⟩ ≠
      tileTag (fun _ => 1) ([0,0] : Word) ⟨1, by decide⟩ := by
  intro he
  have h := congrArg Prod.snd he
  norm_num [tileTag] at h

theorem different_label_tag_control :
    tileTag (fun _ => 1) ([0] : Word) ⟨0, by decide⟩ ≠
      tileTag (fun _ => 1) ([1] : Word) ⟨0, by decide⟩ := by
  intro he
  have h := congrArg Prod.fst he
  norm_num [tileTag] at h

theorem boundary_mass_control :
    clipAt (fun _ => 1) ([0] : Word) 1 2 ⟨0, by decide⟩ = 0 := by
  norm_num [clipAt, intervalMass]

end Psc.BestPeresTransfer

#print axioms Psc.BestPeresTransfer.estimate_rate
#print axioms Psc.BestPeresTransfer.window_mass_le_unmatched
#print axioms Psc.BestPeresTransfer.matched_point
#print axioms Psc.BestPeresTransfer.tag_diagonal
#print axioms Psc.BestPeresTransfer.whole_diagonal_of_window
#print axioms Psc.BestPeresTransfer.late_window_bound
#print axioms Psc.BestPeresTransfer.whole_target_of_estimate
#print axioms Psc.BestPeresTransfer.prefixes_of_incidence
#print axioms Psc.BestPeresTransfer.seed_packets_diagonal_of_estimate
#print axioms Psc.BestPeresTransfer.seed_hereditarily_productive_of_estimate
#print axioms Psc.BestPeresTransfer.terminates_of_finite_seed_of_estimate
#print axioms Psc.BestPeresTransfer.repeated_label_tag_control
#print axioms Psc.BestPeresTransfer.different_label_tag_control
#print axioms Psc.BestPeresTransfer.boundary_mass_control
