/- # Exact strict-system realization into quantitative seed packets

An ordinal of the complete literal reduction embeds the selected marked
factor into the complete tracks by balanced prefix cancellation. Every
selected mark and ordinal is retained, including repeated factor values.
The estimate supplies a diagonal path. Literal path lifting and strict
child closure contradict that path. No determinant restriction or
additional seed-finiteness hypothesis enters this adapter.
-/
import PscVerif.StrictSystemCore
import BestPeresTransfer

namespace Psc.C4StrictQuantitative

open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.BHBoundedFactors
open Psc.BestPeresTransfer Matrix
open scoped BigOperators

/-- Actual marks in both complete tracks at the specified factor ordinal. -/
structure FactorPlaced (u v : Word) (m : MarkedPair) (j : ℕ) where
  atOrdinal : (red u v)[j]? = some m.words
  top : Mark u
  bottom : Mark v
  top_before : top.before =
    (((red u v).take j).map Prod.fst).flatten ++ m.top.before
  bottom_before : bottom.before =
    (((red u v).take j).map Prod.snd).flatten ++ m.bottom.before
  top_letter : top.letter = m.top.letter
  bottom_letter : bottom.letter = m.bottom.letter

def FactorPlaced.whole {u v : Word} {m : MarkedPair} {j : ℕ}
    (e : FactorPlaced u v m j) : MarkedPair :=
  ⟨(u,v), e.top, e.bottom⟩

/-- Construct whole marks from the literal complete reduction and ordinal. -/
def placeFactor {u v : Word} (hbal : Equiv1 u v) (m : MarkedPair)
    (j : ℕ) (hj : (red u v)[j]? = some m.words) : FactorPlaced u v m j := by
  have hlt : j < (red u v).length := by
    by_cases h : j < (red u v).length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hj
      contradiction
  have he : (red u v)[j] = m.words := by
    rw [List.getElem?_eq_getElem hlt] at hj
    exact Option.some.inj hj
  have hsplit : red u v =
      (red u v).take j ++ m.words :: (red u v).drop (j+1) := by
    calc
      red u v = (red u v).take j ++ (red u v).drop j :=
        (List.take_append_drop j _).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hlt, he]
  let a := (((red u v).take j).map Prod.fst).flatten
  let b := (((red u v).take j).map Prod.snd).flatten
  let c := (((red u v).drop (j+1)).map Prod.fst).flatten
  let d := (((red u v).drop (j+1)).map Prod.snd).flatten
  have hu : u = a ++ m.words.1 ++ c := by
    have htop := red_top hbal.length_eq
    rw [hsplit] at htop
    simpa only [List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, ← List.append_assoc, a, c] using htop.symm
  have hv : v = b ++ m.words.2 ++ d := by
    have hbot := red_bot hbal.length_eq
    rw [hsplit] at hbot
    simpa only [List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, ← List.append_assoc, b, d] using hbot.symm
  let top : Mark u := ⟨a ++ m.top.before, m.top.letter, m.top.after ++ c, by
    rw [hu]
    simpa [List.append_assoc] using
      congrArg (fun w => a ++ w ++ c) m.top.split⟩
  let bottom : Mark v := ⟨b ++ m.bottom.before, m.bottom.letter, m.bottom.after ++ d, by
    rw [hv]
    simpa [List.append_assoc] using
      congrArg (fun w => b ++ w ++ d) m.bottom.split⟩
  exact ⟨hj, top, bottom, rfl, rfl, rfl, rfl⟩

theorem FactorPlaced.packet_eq {u v : Word} {m : MarkedPair} {j : ℕ}
    (e : FactorPlaced u v m j) (hbal : Equiv1 u v) :
    e.whole.packet = m.packet := by
  have hp : Equiv1
      (((red u v).take j).map Prod.fst).flatten
      (((red u v).take j).map Prod.snd).flatten :=
    equiv1_join _ (fun U hU => (red_isBlock hbal U (List.mem_of_mem_take hU)).2.1)
  change (⟨e.top.letter, e.bottom.letter, residual e.top.before e.bottom.before⟩ : Packet) = m.packet
  rw [e.top_letter, e.bottom_letter, e.top_before, e.bottom_before, residual_trim hp]
  rfl

theorem FactorPlaced.top_address {u v : Word} {m : MarkedPair} {j : ℕ}
    (e : FactorPlaced u v m j) :
    e.top.index = (((red u v).take j).map Prod.fst).flatten.length + m.top.index := by
  simpa only [Mark.index, List.length_append] using congrArg List.length e.top_before

theorem FactorPlaced.bottom_address {u v : Word} {m : MarkedPair} {j : ℕ}
    (e : FactorPlaced u v m j) :
    e.bottom.index = (((red u v).take j).map Prod.snd).flatten.length + m.bottom.index := by
  simpa only [Mark.index, List.length_append] using congrArg List.length e.bottom_before

theorem FactorPlaced.overlap_iff {u v : Word} {m : MarkedPair} {j : ℕ}
    (e : FactorPlaced u v m j) (hbal : Equiv1 u v) (ℓ : Fin 3 → ℝ) :
    e.whole.Overlaps ℓ ↔ m.Overlaps ℓ := by
  simp only [MarkedPair.overlaps_iff, e.packet_eq hbal]

/-- Literal transport to the estimate's exact native packet set. -/
theorem seed_packet_of_factor_ordinal (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    (T : WordPair) (hbal : Equiv1 T.1 T.2) (n j : ℕ) (m : MarkedPair)
    (hj : (red ((subst s)^[n] T.1) ((subst s)^[n] T.2))[j]? = some m.words)
    (hi : m.packet.Interior ℓ) : m.packet ∈ seedPackets s ℓ T := by
  have hbaln := equiv1_iterate_subst s n hbal
  let e := placeFactor hbaln m j hj
  refine ⟨n, e.top, e.bottom, ?_, e.packet_eq hbaln⟩
  exact (e.overlap_iff hbaln ℓ).mpr ((m.overlaps_iff ℓ).mpr hi)

/-- Positive lengths and a nonempty balanced block supply actual first
occurrences with a strictly positive common interior. -/
theorem block_marked_overlap (ℓ : Fin 3 → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (T : WordPair) (hT : IsBlock T) :
    ∃ m : MarkedPair, m.words = T ∧ m.packet.Interior ℓ := by
  have hbot : T.2 ≠ [] := fun e => hT.1
    (List.length_eq_zero_iff.mp (by simpa [e] using hT.2.1.length_eq))
  cases T with
  | mk u v =>
    cases u with
    | nil => exact False.elim (hT.1 rfl)
    | cons a u =>
      cases v with
      | nil => exact False.elim (hbot rfl)
      | cons b v =>
        let m : MarkedPair := ⟨(a::u,b::v), ⟨[],a,u,rfl⟩, ⟨[],b,v,rfl⟩⟩
        refine ⟨m, rfl, (m.overlaps_iff ℓ).mp ?_⟩
        have hmin : 0 < min (ℓ a) (ℓ b) := lt_min (hpos a) (hpos b)
        obtain ⟨x, hx, hxm⟩ := exists_between hmin
        change ∃ y, physicalLength ℓ [] < y ∧
          y < physicalLength ℓ [] + ℓ a ∧
          physicalLength ℓ [] < y ∧ y < physicalLength ℓ [] + ℓ b
        simp only [physicalLength_nil, zero_add]
        exact ⟨x, hx, (lt_min_iff.mp hxm).1, hx, (lt_min_iff.mp hxm).2⟩

section Strict
variable (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
  (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
  (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
  (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
  (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
  (T : WordPair) (h : BestPeresEstimate s ℓ β T)
  (C : Finset WordPair) (hC : Psc.StrictSystem.StrictSystem s C)

include hpos hβ hscale hM hℓ h hC

/-- A packet already realized by a strict word pair cannot meet the
estimated seed packets. Literal child-path lifting and closure give
the contradiction, independently of finite seed carrier enumeration. -/
theorem no_realized_seed_packet_of_estimate
    (m : MarkedPair) (hp : m.packet ∈ seedPackets s ℓ T) :
    m.words ∉ C := by
  intro hm
  obtain ⟨q, hpath, hdiag⟩ :=
    seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ T h _ hp
  obtain ⟨U, hchild, _, hco⟩ :=
    packet_path_literal_target s ℓ hpos m (hC.isBlock _ hm) hpath hdiag
  exact hC.noncoincident U (hC.reflTransGen_mem hm hchild) hco

/-- A positive overlap in an actual factor ordinal cannot be a member
of a literal strict system if the whole seed has the estimate. -/
theorem no_marked_strict_factor_of_estimate
    (hbal : Equiv1 T.1 T.2) (m : MarkedPair) (n j : ℕ)
    (hj : (red ((subst s)^[n] T.1) ((subst s)^[n] T.2))[j]? = some m.words)
    (hi : m.packet.Interior ℓ) : m.words ∉ C := by
  exact no_realized_seed_packet_of_estimate s ℓ β hpos hβ hscale hM hℓ T h C hC m
    (seed_packet_of_factor_ordinal s ℓ T hbal n j m hj hi)

/-- Every literal factor is excluded from the strict system. Selecting
the two first actual letters supplies positive interior overlap. -/
theorem no_strict_factor_of_estimate (hbal : Equiv1 T.1 T.2)
    (n j : ℕ) {U : WordPair}
    (hj : (red ((subst s)^[n] T.1) ((subst s)^[n] T.2))[j]? = some U) : U ∉ C := by
  intro hU
  obtain ⟨m, hm, hi⟩ := block_marked_overlap ℓ hpos U (hC.isBlock U hU)
  have hj' : (red ((subst s)^[n] T.1) ((subst s)^[n] T.2))[j]? = some m.words := by
    simpa only [hm] using hj
  exact no_marked_strict_factor_of_estimate s ℓ β hpos hβ hscale hM hℓ
    T h C hC hbal m n j hj' hi (by simpa only [hm] using hU)

/-- A strict system cannot intersect the actual full child reachability
of an estimated seed. This is not an arbitrary-carrier extraction lemma. -/
theorem no_strict_reachable_of_estimate (hT : IsBlock T)
    {U : WordPair} (hreach : Relation.ReflTransGen (Child s) T U) : U ∉ C := by
  obtain ⟨n, hn⟩ := (reflTransGen_child_iff s hT).mp hreach
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hn
  exact no_strict_factor_of_estimate s ℓ β hpos hβ hscale hM hℓ
    T h C hC hT.2.1 n j hj

end Strict

/-- A single actual balanced block with the estimate is productive, even
when neither the full factor set nor its packet set is known finite. -/
theorem productive_of_block_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (hT : IsBlock T) (h : BestPeresEstimate s ℓ β T) :
    Psc.StrictSystem.Productive s T := by
  obtain ⟨m, hm, hi⟩ := block_marked_overlap ℓ hpos T hT
  subst T
  have hp : m.packet ∈ seedPackets s ℓ m.words := by
    exact ⟨0, m.top, m.bottom, (m.overlaps_iff ℓ).mpr hi, rfl⟩
  obtain ⟨q, hpath, hdiag⟩ :=
    seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ m.words h _ hp
  obtain ⟨U, hchild, _, hco⟩ :=
    packet_path_literal_target s ℓ hpos m hT hpath hdiag
  exact Psc.TerminationFactors.productive_of_full_child_path hchild hco

/-- All-balanced estimates exclude any nonempty child-closed literal bad
set, even if it is infinite. This is only a statement about actual
irreducible balanced blocks, not arbitrary abstract C4 carriers. -/
theorem no_closed_strict_set_of_all_balanced_estimate
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (h : ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate s ℓ β T)
    (C : Set WordPair) (hnc : ∀ T ∈ C, T.1 ≠ T.2)
    (hb : ∀ T ∈ C, IsBlock T)
    (hclosed : ∀ T ∈ C, ∀ U, Child s T U → U ∈ C) :
    ¬ C.Nonempty := by
  rintro ⟨T, hT⟩
  obtain ⟨U, hpath, hco⟩ :=
    productive_of_block_estimate s ℓ β hpos hβ hscale hM hℓ
      T (hb T hT) (h T (hb T hT).2.1)
  have reach_mem {W : WordPair} (hreach : Relation.ReflTransGen (ChildNC s) T W) :
      W ∈ C := by
    induction hreach with
    | refl => exact hT
    | tail _ hstep ih => exact hclosed _ ih _ hstep.2
  exact hnc U (reach_mem hpath) hco

/-- Estimate on every balanced pair rules out *any* finite strict system
directly, with no required realization from a distinguished swap seed. -/
theorem no_strictSystem_of_all_balanced_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (h : ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate s ℓ β T)
    (C : Finset WordPair) : ¬ Psc.StrictSystem.StrictSystem s C := by
  intro hC
  obtain ⟨T, hT⟩ := hC.nonempty
  exact no_strict_reachable_of_estimate s ℓ β hpos hβ hscale hM hℓ T
    (h T (hC.equiv1 T hT)) C hC (hC.isBlock T hT) .refl hT

/-! Adversarial controls: equal local block values retain separate complete
ordinal addresses, and the missing next factor cannot be fabricated. -/

def repeatMark : MarkedPair :=
  ⟨([0,1], [1,0]), ⟨[],0,[1],rfl⟩, ⟨[],1,[0],rfl⟩⟩

theorem repeated_factor_ordinal_control :
    ∃ (e₀ : FactorPlaced [0,1,0,1] [1,0,1,0] repeatMark 0)
      (e₁ : FactorPlaced [0,1,0,1] [1,0,1,0] repeatMark 1),
      e₀.top.index = 0 ∧ e₁.top.index = 2 ∧
      e₀.bottom.index = 0 ∧ e₁.bottom.index = 2 ∧
      e₀.whole.packet = e₁.whole.packet := by
  have hb : Equiv1 ([0,1,0,1] : Word) [1,0,1,0] := by decide
  let e₀ := placeFactor hb repeatMark 0 (by decide)
  let e₁ := placeFactor hb repeatMark 1 (by decide)
  refine ⟨e₀,e₁, ?_, ?_, ?_, ?_, (e₀.packet_eq hb).trans (e₁.packet_eq hb).symm⟩
  · rw [e₀.top_address]; decide
  · rw [e₁.top_address]; decide
  · rw [e₀.bottom_address]; decide
  · rw [e₁.bottom_address]; decide

theorem missing_ordinal_control :
    ¬ Nonempty (FactorPlaced [0,1,0,1] [1,0,1,0] repeatMark 2) := by
  rintro ⟨e⟩
  have h := e.atOrdinal
  revert h
  decide

/-- Positive-length expanding, but reducible/singular, ternary
Thue--Morse control. It has an actual closed strict carrier, so an
arbitrary-substitution exclusion without standing premises would be false. -/
def tm3 (a : Fin 3) : Word :=
  if a = 0 then [0,1] else if a = 1 then [1,0] else [2,2]

theorem tm3_length_control :
    ∀ a : Fin 3, physicalLength (fun _ => (1 : ℝ)) (tm3 a) = 2 := by
  intro a
  fin_cases a <;> norm_num [tm3]

def tm3Carrier : Finset WordPair :=
  {repeatMark.words, repeatMark.words.swap}

theorem tm3_strict_control : Psc.StrictSystem.StrictSystem tm3 tm3Carrier where
  nonempty := ⟨repeatMark.words, by decide⟩
  isBlock := by decide
  noncoincident := by decide
  closed := by decide

theorem tm3_strict_not_productive_control :
    ¬ Psc.StrictSystem.Productive tm3 repeatMark.words := by
  rintro ⟨U,hpath,hco⟩
  exact tm3_strict_control.noncoincident U
    (tm3_strict_control.reflTransGen_mem (by decide : repeatMark.words ∈ tm3Carrier)
      (hpath.lift id fun _ _ e => e.2)) hco

end Psc.C4StrictQuantitative
