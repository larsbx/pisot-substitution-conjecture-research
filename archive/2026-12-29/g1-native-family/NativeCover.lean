import NativeGeometry
import PacketLengthBound
import Exact

namespace Psc.G1Family
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceAncestry
open Psc.RenewalPacketBound Psc.RenewalEnumeration
open scoped Classical

def Present (k : ℕ) (p : Packet) (r : Family.Row) : Prop :=
  r ∈ (Family.carrier k).rows ∧ code p = r.p

noncomputable def packets (k : ℕ) : Finset Packet :=
  ((Family.carrier k).rows.map Family.Row.p).toFinset.preimage code code_injective.injOn

theorem mem_packets {k : ℕ} {p : Packet} :
    p ∈ packets k ↔ ∃ r, Present k p r := by
  simp only [packets,Finset.mem_preimage,List.mem_toFinset,List.mem_map,Present]
  constructor <;> rintro ⟨r,h,he⟩ <;> exact ⟨r,h,he.symm⟩

noncomputable def rank (k : ℕ) (p : Packet) : ℕ :=
  if h : ∃ r, Present k p r then h.choose.rank else 0

theorem rank_at {k : ℕ} (hk : 1 ≤ k) {p : Packet} {r : Family.Row}
    (h : Present k p r) : rank k p = r.rank := by
  have e : ∃ r, Present k p r := ⟨r,h⟩
  rw [rank,dite_eq_left e]
  have eq := e.choose_spec.2.symm.trans h.2
  have h1 := Family.literal_rank hk e.choose_spec.1
  have h2 := Family.literal_rank hk h.1
  apply Nat.le_antisymm
  · apply h1.2.2; rw [eq]; exact h2.2.1
  · apply h2.2.2; rw [← eq]; exact h1.2.1

theorem native_cover {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : Root k x) :
    RankedCover (sigma k) (lengths x) (packets k) (rank k) := by
  constructor
  · intro T hT m n hov
    have hi := (MarkedPair.overlaps_iff _ _).mp hov
    exact Finset.mem_coe.mpr (mem_packets.mpr
      (Family.geo_seed hk hx.2.2 (seed_marks hT m n) ((overlap hx _).mpr hi)))
  · intro p hp q h
    obtain ⟨r,hr⟩ := mem_packets.mp hp
    have ht := (digit_iff k p (code q)).mpr ⟨q,h.1,rfl⟩
    rw [hr.2] at ht
    obtain ⟨v,hv,he,_⟩ := Family.geo_closed hk hx.2.2 hr.1 ((overlap hx _).mpr h.2) ht
    exact mem_packets.mpr ⟨v,hv,he⟩
  · intro p hp hn
    obtain ⟨r,hr⟩ := mem_packets.mp hp
    have hne : r.p.diag ≠ true := by rw [← hr.2,ne_eq,code_diag]; exact hn
    obtain ⟨v,hv,hi,ht,he⟩ := Family.geo_descend hk hx.2.2 hr.1 hne
    rw [← hr.2] at ht
    obtain ⟨q,hq,hc⟩ := (digit_iff k p v.p).mp ht
    have hh : Present k q v := ⟨hv,hc⟩
    refine ⟨q,mem_packets.mpr ⟨v,hh⟩,⟨hq,(overlap hx q).mp (hc.symm ▸ hi)⟩,?_⟩
    rw [rank_at hk hr,rank_at hk hh,he]
    exact Nat.lt_succ_self _

theorem depth_le {k : ℕ} (hk : 1 ≤ k) : packetDepth (packets k) (rank k) ≤ Family.depth k := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨r,hr⟩ := mem_packets.mp hp
  rw [rank_at hk hr]
  exact (Family.literal_rank hk hr.1).1

theorem image_eq {k : ℕ} (hk : 1 ≤ k) : imageBound (sigma k) = k+2 := by
  apply Nat.le_antisymm
  · apply max_le (by omega)
    apply Finset.sup_le
    intro a _
    fin_cases a <;> simp [sigma]; omega
  · have h := image_len_le (sigma k) 1
    simpa [sigma,Nat.add_assoc] using h

def envelope (k : ℕ) : ℕ := 2 * (k+2) ^ (Family.depth k + 2)

theorem budget_le {k : ℕ} (hk : 1 ≤ k) :
    lengthBudget (sigma k) 2 (packets k) (rank k) ≤ envelope k := by
  rw [lengthBudget,image_eq hk,envelope]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (depth_le hk) _))

theorem tracks {k : ℕ} (hk : 1 ≤ k) (U : WordPair) (hu : U ∈ bpaStatesNC (sigma k)) :
    U.1.length ≤ envelope k ∧ U.2.length ≤ envelope k := by
  obtain ⟨x,hx⟩ := root_exists hk
  obtain ⟨hu1,hu2⟩ := actual_length_bound _ _ _ _ (positive hx) hx.1.le (scaling hx)
    (primitive hk) _ _ (native_cover hk hx) U hu
  exact ⟨hu1.trans (budget_le hk),hu2.trans (budget_le hk)⟩

theorem tail_tracks {k : ℕ} (hk : 4 ≤ k) (U : WordPair) (hu : U ∈ bpaStatesNC (sigma k)) :
    U.1.length ≤ 2*(k+2)^6 ∧ U.2.length ≤ 2*(k+2)^6 := by
  have e : envelope k = 2*(k+2)^6 := by
    simp [envelope,Family.depth,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega]
  rw [← e]
  exact tracks (by omega) U hu

theorem small_tracks {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 3) (U : WordPair)
    (hu : U ∈ bpaStatesNC (sigma k)) :
    let L := if k = 1 then 86093442 else if k = 2 then 131072 else 156250
    U.1.length ≤ L ∧ U.2.length ≤ L := by
  have e : envelope k = if k = 1 then 86093442 else if k = 2 then 131072 else 156250 := by
    interval_cases k <;> decide +kernel
  dsimp only
  rw [← e]
  exact tracks hk U hu

theorem enumeration {k : ℕ} (hk : 1 ≤ k) :
    ∃ A, scan (sigma k) (wordCount (envelope k) * wordCount (envelope k) - 6) seeds = some A ∧
      (↑A : Set WordPair) = bpaStatesNC (sigma k) :=
  scan_with_length_budget _ _ (tracks hk)

theorem path_rtg {s : Sigma} {p q : WordPair} {n : ℕ}
    (h : Psc.RenewalReflection.PathN s n p q) :
    Relation.ReflTransGen (ChildNC s) p q := by
  induction h with
  | zero => exact .refl
  | succ he _ ih => exact .head he ih

theorem selected_hit {k : ℕ} (hk : 1 ≤ k) (p : WordPair) (hp : p ∈ bpaStatesNC (sigma k)) :
    ∃ q : WordPair, q.1 = q.2 ∧ ∃ n ≤ wordCount (envelope k) * wordCount (envelope k) - 1,
      Psc.RenewalReflection.PathN (sigma k) n p q := by
  obtain ⟨x,hx⟩ := root_exists hk
  obtain ⟨q,hq,n,_,hn⟩ := certified_selected_hit _ _ _ _ (positive hx) hx.1.le (scaling hx)
    (primitive hk) _ _ (native_cover hk hx) p hp
  exact productive_hit_length_bound _ _ (tracks hk) p hp ⟨q,path_rtg hn,hq⟩

end Psc.G1Family
