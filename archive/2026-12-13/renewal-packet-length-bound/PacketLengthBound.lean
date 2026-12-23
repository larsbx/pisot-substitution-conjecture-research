import PscVerif.BHBoundedFactors
import NativeEnumeration

/-! Convert a complete literal ranked overlap-packet certificate to an
integer length envelope. The numerical bound uses only the rank maximum,
literal image lengths, and a primitive integer matrix-power witness.
It needs neither numerical Perron approximation nor an assumed word bound. -/
namespace Psc.RenewalPacketBound

open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceAncestry
open Psc.BHFiniteReachability Psc.RenewalEnumeration

abbrev Sigma := Fin 3 → Word

/-- A finite complete literal carrier for every ordered seed and
a selected full integral labelled-zero descent for every strict vertex. -/
structure RankedCover (s : Sigma) (ℓ : Fin 3 → ℝ)
    (C : Finset Packet) (rank : Packet → Nat) : Prop where
  seedsCovered : ∀ T ∈ (seeds : Finset WordPair), CoversWords ℓ T (↑C : Set Packet)
  closed : ∀ p ∈ C, ∀ q, InteriorStep s ℓ p q → q ∈ C
  descend : ∀ p ∈ C, ¬p.Diagonal →
    ∃ q ∈ C, InteriorStep s ℓ p q ∧ rank q < rank p

def packetDepth (C : Finset Packet) (rank : Packet → Nat) : Nat := C.sup rank

def imageBound (s : Sigma) : Nat :=
  max 1 ((Finset.univ : Finset (Fin 3)).sup fun a => (s a).length)

theorem image_len_le (s : Sigma) (a : Fin 3) : (s a).length ≤ imageBound s :=
  le_trans (Finset.le_sup (f := fun b => (s b).length) (Finset.mem_univ a)) (le_max_right _ _)

/-- Executable check of the exact primitive matrix-power witness. -/
def primitiveCheck (s : Sigma) (K : Nat) : Bool :=
  (List.finRange 3).all fun a => (List.finRange 3).all fun b =>
    decide (0 < (inc s ^ K) a b)

theorem primitiveCheck_iff (s : Sigma) (K : Nat) :
    primitiveCheck s K = true ↔ ∀ a b, 0 < (inc s ^ K) a b := by
  simp [primitiveCheck, List.all_eq_true]

/-- All numeric parameters are obtained from literal data. K is a
certified positive integer matrix-power exponent, not a length bound. -/
def lengthBudget (s : Sigma) (K : Nat) (C : Finset Packet) (rank : Packet → Nat) : Nat :=
  2 * imageBound s ^ (packetDepth C rank + K)

private theorem markBounds (ℓ : Fin 3 → ℝ) (hn : ∀ a, 0 ≤ ℓ a)
    {w : Word} (m : Mark w) :
    0 ≤ physicalLength ℓ m.before ∧
      physicalLength ℓ m.before + ℓ m.letter ≤ physicalLength ℓ w := by
  refine ⟨physicalLength_nonneg ℓ hn _, ?_⟩
  have h := congrArg (physicalLength ℓ) m.split
  rw [physicalLength_append, physicalLength_cons] at h
  linarith [physicalLength_nonneg ℓ hn m.after]

/-- Exact length-zero cut, from a full integral zero, not only physical equality. -/
theorem zero_tileCut (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (m : MarkedPair) (hz : m.packet.delta = 0) :
    TileCut s ℓ β m 0 := by
  have hzero : residual m.top.before m.bottom.before = 0 := hz
  have hbal := equiv1_of_parikhZ_eq (sub_eq_zero.mp hzero)
  refine ⟨m.top.before,m.bottom.before,m.top.letter::m.top.after,
    m.bottom.letter::m.bottom.after,m.top.split,m.bottom.split,hbal,?_,?_⟩
  · simp
  · simpa using le_add_of_nonneg_right (a := physicalLength ℓ m.top.before)
      (le_of_lt (hpos m.top.letter))

/-- Lift one actual literal digit step, preserving the exact number of
remaining rounds. Adapt the native packet_path_tileCut head step. -/
theorem prepend_tileCut (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 0 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    {p q : Packet} (he : InteriorStep s ℓ p q) (n : Nat)
    (hnext : ∀ m : MarkedPair, m.packet = q → TileCut s ℓ β m n)
    (m : MarkedPair) (hm : m.packet = p) : TileCut s ℓ β m (n+1) := by
  have hedge : DigitStep s m.packet q := by simpa only [hm] using he.1
  obtain ⟨dt,db,hr⟩ := hedge
  have hpacket : (m.inflate s dt db).packet = q :=
    (m.inflate_packet s dt db).trans hr.symm
  obtain ⟨u,v,ru,rv,hu,hv,hbal,hlo,hhi⟩ := hnext (m.inflate s dt db) hpacket
  refine ⟨u,v,ru,rv,?_,?_,hbal,?_,?_⟩
  · simpa only [Function.iterate_succ_apply, MarkedPair.inflate] using hu
  · simpa only [Function.iterate_succ_apply, MarkedPair.inflate] using hv
  · have hd := (markBounds ℓ (fun a => le_of_lt (hpos a)) dt).1
    change β ^ n * physicalLength ℓ (subst s m.top.before ++ dt.before) ≤ _ at hlo
    rw [physicalLength_append, physicalLength_subst s ℓ β hscale] at hlo
    have hmul := mul_nonneg (le_of_lt (pow_pos hβ n)) hd
    rw [pow_succ]
    nlinarith
  · have hd := (markBounds ℓ (fun a => le_of_lt (hpos a)) dt).2
    rw [hscale] at hd
    change physicalLength ℓ dt.before + ℓ dt.letter ≤ β * ℓ m.top.letter at hd
    change _ ≤ β ^ n * (physicalLength ℓ (subst s m.top.before ++ dt.before) + ℓ dt.letter) at hhi
    rw [physicalLength_append, physicalLength_subst s ℓ β hscale] at hhi
    have hmul := mul_le_mul_of_nonneg_left hd (le_of_lt (pow_pos hβ n))
    rw [pow_succ]
    nlinarith

/-- The certified rank is a common padded depth for every realization
of that packet, also when a chosen path descends by more than one rank. -/
theorem rank_tileCut (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 0 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (C : Finset Packet) (rank : Packet → Nat) (cert : RankedCover s ℓ C rank)
    (p : Packet) (hp : p ∈ C) :
    ∀ m : MarkedPair, m.packet = p → TileCut s ℓ β m (rank p) := by
  have aux : ∀ n : Nat, ∀ q ∈ C, rank q = n →
      ∀ m : MarkedPair, m.packet = q → TileCut s ℓ β m n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq hr m hm
      by_cases hd : q.Diagonal
      · apply TileCut.pad s ℓ β hβ hscale (zero_tileCut s ℓ β hpos m ?_) (Nat.zero_le _)
        exact (congrArg Packet.delta hm).trans hd.2
      · obtain ⟨r,hrC,he,hlt⟩ := cert.descend q hq hd
        have hlt' : rank r < n := hr ▸ hlt
        have next := ih (rank r) hlt' r hrC rfl
        exact TileCut.pad s ℓ β hβ hscale
          (prepend_tileCut s ℓ β hpos hβ hscale he (rank r) next m hm) (by omega)
  exact aux (rank p) p hp rfl

theorem common_tileCut (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 0 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (C : Finset Packet) (rank : Packet → Nat) (cert : RankedCover s ℓ C rank)
    (m : MarkedPair) (hm : m.packet ∈ C) :
    TileCut s ℓ β m (packetDepth C rank) :=
  TileCut.pad s ℓ β hβ hscale
    (rank_tileCut s ℓ β hpos hβ hscale C rank cert m.packet hm m rfl)
    (Finset.le_sup (f := rank) hm)

theorem rank_diagonal (s : Sigma) (ℓ : Fin 3 → ℝ)
    (C : Finset Packet) (rank : Packet → Nat) (cert : RankedCover s ℓ C rank)
    (p : Packet) (hp : p ∈ C) :
    ∃ q, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal := by
  have aux : ∀ n : Nat, ∀ r ∈ C, rank r = n →
      ∃ q, Relation.ReflTransGen (InteriorStep s ℓ) r q ∧ q.Diagonal := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r hr hnr
      by_cases hd : r.Diagonal
      · exact ⟨r,.refl,hd⟩
      · obtain ⟨u,hu,he,hlt⟩ := cert.descend r hr hd
        have hlt' : rank u < n := hnr ▸ hlt
        obtain ⟨q,hpath,hdiag⟩ := ih (rank u) hlt' u hu rfl
        exact ⟨q,.head he hpath,hdiag⟩
  exact aux (rank p) p hp rfl

private theorem phys_upper (ℓ : Fin 3 → ℝ) (M : ℝ)
    (hM : ∀ a, ℓ a ≤ M) (w : Word) :
    physicalLength ℓ w ≤ (w.length : ℝ) * M := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [physicalLength_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hM a]

private theorem phys_mem_lower (ℓ : Fin 3 → ℝ) (hn : ∀ a, 0 ≤ ℓ a)
    (w : Word) (a : Fin 3) (ha : a ∈ w) : ℓ a ≤ physicalLength ℓ w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    rw [physicalLength_cons]
    rcases List.mem_cons.mp ha with h | h
    · rw [h]
      linarith [physicalLength_nonneg ℓ hn w]
    · linarith [ih h, hn b]

/-- The expansion factor is bounded by the largest literal image length. -/
theorem beta_le_imageBound (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a) :
    β ≤ (imageBound s : ℝ) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) ℓ
    Finset.univ_nonempty
  have hM : ∀ b, ℓ b ≤ ℓ a := fun b => ha b (Finset.mem_univ b)
  have hl : ((s a).length : ℝ) ≤ imageBound s := by
    exact_mod_cast image_len_le s a
  have h := (phys_upper ℓ (ℓ a) hM (s a)).trans
    (mul_le_mul_of_nonneg_right hl (hpos a).le)
  rw [hscale a] at h
  exact (mul_le_mul_iff_of_pos_right (hpos a)).mp h

/-- The primitive power witness bounds every letter-length ratio, with
no division or approximate eigenvector entering the numeric certificate. -/
theorem primitive_ratio (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (hpos : ∀ a, 0 < ℓ a)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hprim : ∀ a b, 0 < (inc s ^ K) a b) (a b : Fin 3) :
    ℓ a ≤ β^K * ℓ b := by
  have hm : a ∈ (subst s)^[K] [b] := by
    apply List.count_pos_iff.mp
    rw [count_iterate_subst]
    exact hprim a b
  have hl := phys_mem_lower ℓ (fun c => (hpos c).le) _ a hm
  rwa [physicalLength_iterate s ℓ β hscale, physicalLength_singleton] at hl

private theorem length_mul_max_le (ℓ : Fin 3 → ℝ) (β M : ℝ) (K : Nat)
    (hM : ∀ a, M ≤ β^K * ℓ a) (w : Word) :
    (w.length : ℝ) * M ≤ β^K * physicalLength ℓ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [physicalLength_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hM a]

private theorem red_factor_phys_le (ℓ : Fin 3 → ℝ) (hn : ∀ a, 0 ≤ ℓ a)
    {u v : Word} (hbal : Equiv1 u v) {U : WordPair} (hU : U ∈ red u v) :
    physicalLength ℓ U.1 ≤ physicalLength ℓ u := by
  obtain ⟨pre,post,hsplit⟩ := List.append_of_mem hU
  have hu : u = (pre.map Prod.fst).flatten ++ U.1 ++ (post.map Prod.fst).flatten := by
    rw [← red_top hbal.length_eq, hsplit]
    simp [List.append_assoc]
  rw [hu, physicalLength_append, physicalLength_append]
  linarith [physicalLength_nonneg ℓ hn (pre.map Prod.fst).flatten,
    physicalLength_nonneg ℓ hn (post.map Prod.fst).flatten]

/-- Every actual ordered seed-reachable word has the explicit integer L.
Early generations use the complete whole-word length; late generations use
the native bounded-gap theorem with the rank-certified common cut depth. -/
theorem actual_length_bound (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 ≤ β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hprim : ∀ a b, 0 < (inc s ^ K) a b)
    (C : Finset Packet) (rank : Packet → Nat) (cert : RankedCover s ℓ C rank)
    (U : WordPair) (hU : U ∈ bpaStatesNC s) :
    U.1.length ≤ lengthBudget s K C rank ∧ U.2.length ≤ lengthBudget s K C rank := by
  let D := packetDepth C rank
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) ℓ
    Finset.univ_nonempty
  let M := ℓ a
  have hMpos : 0 < M := hpos a
  have hM : ∀ b, ℓ b ≤ M := fun b => ha b (Finset.mem_univ b)
  have hmin : ∀ b, M ≤ β^K * ℓ b := primitive_ratio s ℓ β K hpos hscale hprim a
  obtain ⟨T,hT,n,hn⟩ := exists_red_of_mem_bpaStatesNC s hU
  have hTblock := seeds_isBlock T hT
  have hbal := equiv1_iterate_subst s n hTblock.2.1
  have hUbal := (red_isBlock hbal U hn).2.1
  have hcover := Psc.BHFiniteCarrier.covers_seed_iterates_of_closed s ℓ β hpos hβpos
    hscale T C (cert.seedsCovered T hT) cert.closed
  have hphysical : physicalLength ℓ U.1 ≤ 2 * β^D * M := by
    by_cases hnD : n < D
    · have hwhole := red_factor_phys_le ℓ (fun b => (hpos b).le) hbal hn
      rw [physicalLength_iterate s ℓ β hscale] at hwhole
      have hTlen : T.1.length = 2 := by
        obtain ⟨b,c,_,rfl⟩ := mem_seeds.mp hT
        rfl
      have hseed := phys_upper ℓ M hM T.1
      rw [hTlen] at hseed
      have hpow : β^n ≤ β^D := pow_le_pow_right₀ hβ (Nat.le_of_lt hnD)
      have hm1 := mul_le_mul_of_nonneg_left hseed (pow_nonneg hβpos.le n)
      norm_num at hm1
      have hm2 := mul_le_mul_of_nonneg_right hpow hMpos.le
      nlinarith
    · let k := n - D
      have he : D + k = n := Nat.add_sub_of_le (Nat.le_of_not_gt hnD)
      have hn' : U ∈ red ((subst s)^[D] ((subst s)^[k] T.1))
          ((subst s)^[D] ((subst s)^[k] T.2)) := by
        simpa only [← Function.iterate_add_apply,he] using hn
      apply factor_bound_of_tileCuts s ℓ β hpos hβpos hscale M hM D
        (equiv1_iterate_subst s k hTblock.2.1) _ hn'
      intro top bottom hover
      exact common_tileCut s ℓ β hpos hβpos hscale C rank cert _ (hcover k top bottom hover)
  have hL := length_mul_max_le ℓ β M K hmin U.1
  have hmult := mul_le_mul_of_nonneg_left hphysical (pow_nonneg hβpos.le K)
  have hL' : (U.1.length : ℝ) * M ≤ (2 * β^(D+K)) * M := by
    rw [pow_add]
    calc
      (U.1.length : ℝ) * M ≤ β^K * physicalLength ℓ U.1 := hL
      _ ≤ β^K * (2 * β^D * M) := hmult
      _ = (2 * (β^D * β^K)) * M := by ring
  have hLr : (U.1.length : ℝ) ≤ 2 * β^(D+K) :=
    (mul_le_mul_iff_of_pos_right hMpos).mp hL'
  have hb := beta_le_imageBound s ℓ β hpos hscale
  have hpow := pow_le_pow_left₀ hβpos.le hb (D+K)
  have hfinal : (U.1.length : ℝ) ≤ (lengthBudget s K C rank : ℝ) := by
    unfold lengthBudget
    push_cast
    exact hLr.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have ht : U.1.length ≤ lengthBudget s K C rank := by exact_mod_cast hfinal
  exact ⟨ht,by rwa [← hUbal.length_eq]⟩

/-- Complete finite enumeration now has an integer budget derived directly
from the overlap rank certificate and primitive matrix exponent. -/
theorem certified_enumeration (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 ≤ β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hprim : ∀ a b, 0 < (inc s ^ K) a b)
    (C : Finset Packet) (rank : Packet → Nat) (cert : RankedCover s ℓ C rank) :
    let L := lengthBudget s K C rank
    ∃ A, scan s (wordCount L * wordCount L - 6) seeds = some A ∧
      (↑A : Set WordPair) = bpaStatesNC s :=
  scan_with_length_budget s _ (actual_length_bound s ℓ β K hpos hβ hscale hprim C rank cert)

/-- Diagonal descent also gives the separate productivity premise, so
the selected coincidence depth is bounded by that same integer envelope. -/
theorem certified_selected_hit (s : Sigma) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 ≤ β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hprim : ∀ a b, 0 < (inc s ^ K) a b)
    (C : Finset Packet) (rank : Packet → Nat) (cert : RankedCover s ℓ C rank)
    (p : WordPair) (hp : p ∈ bpaStatesNC s) :
    let L := lengthBudget s K C rank
    ∃ q : WordPair, q.1 = q.2 ∧ ∃ k ≤ wordCount L * wordCount L - 1,
      Psc.RenewalReflection.PathN s k p q := by
  obtain ⟨T,hT,hpath⟩ := hp
  have ht := Psc.BHBoundedFactors.terminates_of_closed_diagonal_cover s ℓ β hpos
    (lt_of_lt_of_le zero_lt_one hβ) hscale T (seeds_isBlock T hT) C
    (cert.seedsCovered T hT) cert.closed (rank_diagonal s ℓ C rank cert)
  exact productive_hit_length_bound s _ (actual_length_bound s ℓ β K hpos hβ hscale hprim C rank cert)
    p ⟨T,hT,hpath⟩ (ht.2 p hpath)

end Psc.RenewalPacketBound

#print axioms Psc.RenewalPacketBound.zero_tileCut
#print axioms Psc.RenewalPacketBound.prepend_tileCut
#print axioms Psc.RenewalPacketBound.rank_tileCut
#print axioms Psc.RenewalPacketBound.common_tileCut
#print axioms Psc.RenewalPacketBound.rank_diagonal
#print axioms Psc.RenewalPacketBound.beta_le_imageBound
#print axioms Psc.RenewalPacketBound.primitive_ratio
#print axioms Psc.RenewalPacketBound.actual_length_bound
#print axioms Psc.RenewalPacketBound.certified_enumeration
#print axioms Psc.RenewalPacketBound.certified_selected_hit

#print axioms Psc.RenewalPacketBound.primitiveCheck_iff
