import C4BalancedPacketCompletion
import PscVerif.OccurrenceSuccessor
import PscVerif.PeriodicPartnerRealizationFinite
import PscVerif.PeriodicPartnerProximal

/-! # Source-bound actual hull realization of potential packets

The first coordinate of the native compatible-history factor supplies an
integer vector of relative starts. Each literal two-address digit step is
realized in the actual inflated placed parents using the exact affine
offset identity. No actual-overlap membership or child relation is hidden
in the hypotheses. -/
namespace Psc.C4HullPacketRealization

open Function Matrix Set
open Psc.Binomial Psc.Incidence Psc.OccurrenceNewborn
open Psc.OccurrenceTransport Psc.OccurrenceSuccessor
open Psc.C4BalancedPacketCompletion
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerProximal
open scoped BigOperators

variable (S : LengthSubst (Fin 3))

theorem literal_length (w : Word) :
    physicalLength S.ℓ w = (w.map S.ℓ).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

theorem exact_scaling (a : Fin 3) :
    physicalLength S.ℓ (S.σ a) = S.β * S.ℓ a := by
  rw [literal_length, S.eigen]

/-- The intrinsic placed scaling law also supplies the exact native
left-eigenrow equation; no independent orientation choice is possible. -/
theorem exact_left_eigen :
    S.ℓ ᵥ* (((inc S.σ).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      S.β • S.ℓ := by
  ext c
  simpa [Matrix.vecMul, dotProduct, Matrix.map_apply, physicalLength, inc_apply]
    using exact_scaling S c

private theorem prefix_mem_place (u v : Word) (a : Fin 3) (x : ℝ) :
    (a, x + physicalLength S.ℓ u) ∈ S.place (u ++ a :: v) x := by
  induction u generalizing x with
  | nil => simp [place]
  | cons b u ih =>
    simp only [List.cons_append, place, List.mem_cons]
    right
    rw [physicalLength_cons, ← add_assoc]
    exact ih (x + S.ℓ b)

/-- The occurrence mark's prefix split is a literal placement in the
native placed-word constructor. -/
theorem mark_mem_place {w : Word} (m : Mark w) (x : ℝ) :
    (m.letter, x + physicalLength S.ℓ m.before) ∈ S.place w x := by
  have h := prefix_mem_place S m.before m.after m.letter x
  rw [← m.split] at h
  exact h

/-- Packet realization in two arbitrary actual placed sets: actual labels
and starts, with the native top-minus-bottom integral offset. -/
def Realizes (P Q : Set (Fin 3 × ℝ)) (p : Packet) : Prop :=
  ∃ x y : ℝ, (p.top, x) ∈ P ∧ (p.bottom, y) ∈ Q ∧
    Psc.OccurrenceTransport.offset S.ℓ p.delta = x - y

/-- A genuine source-image mark produces a genuine placed child. This is
the source-bound affine digit map, in both tracks, not an abstract
transition assumption on the target pair. -/
theorem realizes_digitStep {P Q : Set (Fin 3 × ℝ)} {p q : Packet}
    (h : Realizes S P Q p) (hs : DigitStep S.σ p q) :
    Realizes S (S.inflate P) (S.inflate Q) q := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  obtain ⟨dt, db, rfl⟩ := hs
  refine ⟨S.β * x + physicalLength S.ℓ dt.before,
    S.β * y + physicalLength S.ℓ db.before, ?_, ?_, ?_⟩
  · exact ⟨(p.top, x), hx, mark_mem_place S dt (S.β * x)⟩
  · exact ⟨(p.bottom, y), hy, mark_mem_place S db (S.β * y)⟩
  · change Psc.OccurrenceTransport.offset S.ℓ (incidenceZ S.σ *ᵥ p.delta + Psc.OccurrenceTransport.residual dt.before db.before) = _
    rw [offset_affine S.σ S.ℓ S.β (exact_scaling S), hxy]
    ring

/-- Every finite composable native packet path has a placed realization at
a depth independent of the actual source sets. This stronger quantifier
permits one uniform depth over a finite collection of packets. -/
theorem realizes_path {p q : Packet}
    (h : Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q) :
    ∃ n : ℕ, ∀ P Q : Set (Fin 3 × ℝ), Realizes S P Q p →
      Realizes S (S.inflate^[n] P) (S.inflate^[n] Q) q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun P Q h => h⟩
  | @head p r hpr _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun P Q h => ?_⟩
    simpa only [iterate_succ_apply] using
      hn (S.inflate P) (S.inflate Q) (realizes_digitStep S h hpr.1)

/-- An integral diagonal realized in placed sets is a common labelled tile. -/
theorem common_tile_of_diagonal {P Q : Set (Fin 3 × ℝ)} {p : Packet}
    (h : Realizes S P Q p) (hd : p.Diagonal) : (P ∩ Q).Nonempty := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hstart : x = y := by
    rw [hd.2, Psc.OccurrenceTransport.offset] at hxy
    simp at hxy
    linarith
  exact ⟨(p.top,x), hx, by rw [hd.1, hstart]; exact hy⟩

/-- A productive packet has a depth at which all placed realizations
share an actual labelled tile. No finite seed support is required. -/
theorem depth_of_productive {p : Packet}
    (hp : ∃ q, Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q ∧ q.Diagonal) :
    ∃ n : ℕ, ∀ P Q, Realizes S P Q p →
      (S.inflate^[n] P ∩ S.inflate^[n] Q).Nonempty := by
  obtain ⟨q, hq, hd⟩ := hp
  obtain ⟨n, hn⟩ := realizes_path S hq
  exact ⟨n, fun P Q hr => common_tile_of_diagonal S (hn P Q hr) hd⟩

variable (P : PisotData S) (hR : Bijective (inflateH (S := S)))

/-- Origin displacement over a common actual torus coordinate. It is
the difference of the actual vector lifts, not a guessed lattice offset. -/
theorem origin_integral_displacement {T U : S.Hull}
    (h : torusRealize P hR T = torusRealize P hR U) :
    ∃ d : Fin 3 → ℤ, (∀ a, (d a : ℝ) = realVec P hR U a - realVec P hR T a) ∧
      Psc.OccurrenceTransport.offset S.ℓ d = (origin T).2 - (origin U).2 := by
  let v := realVec P hR U - realVec P hR T
  have hv : v ∈ lattice (Fin 3) := QuotientAddGroup.eq_iff_sub_mem.mp h.symm
  change ∀ a, ∃ n : ℤ, (n : ℝ) = v a at hv
  choose d hd using hv
  refine ⟨d, hd, ?_⟩
  have he : (fun a => (d a : ℝ)) = v := funext hd
  rw [Psc.OccurrenceTransport.offset, he]
  simp only [v, dotProduct_sub, dot_realVec]
  ring

/-- The actual pair of origin tiles has a strict shared interior: even
when one start is exactly zero, both right endpoints are strictly positive. -/
theorem origin_packet_realizes {T U : S.Hull}
    {d : Fin 3 → ℤ} (hd : Psc.OccurrenceTransport.offset S.ℓ d = (origin T).2 - (origin U).2) :
    let p : Packet := ⟨(origin T).1, (origin U).1, d⟩
    Realizes S T.1 U.1 p ∧ p.Interior S.ℓ := by
  dsimp
  have ht := tileAt_spec T 0
  have hu := tileAt_spec U 0
  change (origin T) ∈ T.1 ∧ (origin T).2 ≤ 0 ∧
    0 < (origin T).2 + S.ℓ (origin T).1 at ht
  change (origin U) ∈ U.1 ∧ (origin U).2 ≤ 0 ∧
    0 < (origin U).2 + S.ℓ (origin U).1 at hu
  refine ⟨⟨(origin T).2, (origin U).2, ht.1, hu.1, hd⟩, ?_⟩
  apply (Packet.interior_iff_bounds S.ℓ S.ℓ_pos _).2
  change -S.ℓ (origin T).1 < Psc.OccurrenceTransport.offset S.ℓ d ∧
    Psc.OccurrenceTransport.offset S.ℓ d < S.ℓ (origin U).1
  rw [hd]
  constructor <;> linarith [ht.2.1, ht.2.2, hu.2.1, hu.2.2]

/-- Exact balanced source realization for every actual same-torus pair. -/
theorem same_torus_balanced_origin {T U : S.Hull}
    (h : torusRealize P hR T = torusRealize P hR U) :
    ∃ m : MarkedPair, Equiv1 m.words.1 m.words.2 ∧ m.Overlaps S.ℓ ∧
      m.packet.top = (origin T).1 ∧ m.packet.bottom = (origin U).1 ∧
      Realizes S T.1 U.1 m.packet := by
  obtain ⟨d, _, hd⟩ := origin_integral_displacement S P hR h
  let p : Packet := ⟨(origin T).1, (origin U).1, d⟩
  have hp := origin_packet_realizes S (T:=T) (U:=U) hd
  exact ⟨balancedMark p, balancedMark_balanced p,
    balancedMark_overlaps S.ℓ p hp.2,
    by rw [balancedMark_packet], by rw [balancedMark_packet],
    by rw [balancedMark_packet]; exact hp.1⟩

end Psc.C4HullPacketRealization
