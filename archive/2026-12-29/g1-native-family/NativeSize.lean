import NativeCover

namespace Psc.G1Family
open Psc.OccurrenceTransport Psc.RenewalPacketBound
open scoped Classical

theorem distinct {t : Family.Tree} {a b : ℤ} (h : t.sorted a b = true) :
    (t.rows.map Family.Row.p).Nodup ∧
    ∀ p ∈ t.rows.map Family.Row.p, a < Family.key p ∧ Family.key p < b := by
  induction t generalizing a b with
  | leaf => simp [Family.Tree.rows]
  | node l r t il it =>
    simp only [Family.Tree.sorted,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨hl,bl⟩ := il h.1.2
    obtain ⟨ht,bt⟩ := it h.2
    obtain ⟨ha,hb⟩ := h.1.1
    simp only [Family.Tree.rows,List.map_append,List.map_cons]
    constructor
    · rw [List.nodup_append',List.nodup_cons]
      refine ⟨hl,⟨fun hm => (lt_irrefl _ (bt _ hm).1),ht⟩,?_⟩
      intro p hp hq
      have hb' := (bl _ hp).2
      rcases List.mem_cons.mp hq with rfl | hm
      · exact lt_irrefl _ hb'
      · exact (not_lt.mpr hb'.le) (bt _ hm).1
    · intro p hp
      rcases List.mem_append.mp hp with hm | hm
      · exact ⟨(bl _ hm).1,lt_trans (bl _ hm).2 hb⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨ha,hb⟩
      · exact ⟨lt_trans ha (bt _ hm).1,(bt _ hm).2⟩

theorem realize {k : ℕ} (hk : 1 ≤ k) {r : Family.Row} (hr : r ∈ (Family.carrier k).rows) :
    ∃ p : Packet, code p = r.p := by
  have h := Family.checked (Family.certified k hk).1 hr
  simp only [Family.valid,Bool.and_eq_true_iff] at h
  obtain ⟨ha,hb⟩ := of_decide_eq_true h.1.1.1.1.1.1.1
  exact ⟨⟨⟨_,ha⟩,⟨_,hb⟩,![r.p.x,r.p.y,r.p.z]⟩,rfl⟩

theorem size {k : ℕ} (hk : 1 ≤ k) :
    (packets k).card = if k = 1 then 653 else if k = 2 then 147 else if k = 3 then 75 else 67 := by
  have ok := (Family.certified k hk).1
  simp only [Family.check,Bool.and_eq_true_iff] at ok
  have hn := (distinct ok.1.1.2).1
  have hr : ∀ p ∈ ((Family.carrier k).rows.map Family.Row.p).toFinset, p ∈ Set.range code := by
    intro p hp
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact realize hk hm
  rw [packets,Finset.card_preimage,Finset.filter_true_of_mem hr,
      List.toFinset_card_of_nodup hn,List.length_map]
  match k with
  | 0 => omega
  | 1 => exact congrArg Prod.fst K1.counts
  | 2 => exact congrArg Prod.fst K2.counts
  | 3 => exact congrArg Prod.fst K3.counts
  | n+4 => exact congrArg Prod.fst K4.counts

theorem depth_eq {k : ℕ} (hk : 1 ≤ k) : packetDepth (packets k) (rank k) = Family.depth k := by
  apply Nat.le_antisymm (depth_le hk)
  rw [← (Family.certified k hk).2,Family.maxRank]
  suffices ∀ l : List ℕ, (∀ n ∈ l, n ≤ packetDepth (packets k) (rank k)) →
      ∀ a ≤ packetDepth (packets k) (rank k), l.foldl max a ≤ packetDepth (packets k) (rank k) by
    apply this _ _ 0 (Nat.zero_le _)
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    obtain ⟨p,hp⟩ := realize hk hr
    have hm : Present k p r := ⟨hr,hp⟩
    rw [← rank_at hk hm]
    exact Finset.le_sup (f := rank k) (mem_packets.mpr ⟨r,hm⟩)
  intro l
  induction l with
  | nil => exact fun _ _ ha => ha
  | cons n ns ih =>
    intro h a ha
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (max a n)
      (max_le ha (h n (List.mem_cons_self ..)))

end Psc.G1Family
