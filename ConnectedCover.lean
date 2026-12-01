import Std.Tactic.BVDecide

set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace CC854

abbrev Mask := BitVec 8
abbrev Family := List Mask

/-- A mask represents a subset of the eight points; bit 0 is point 1. -/
def contains (b q : Mask) : Bool := q &&& b == q

def Covers (f : Family) : Prop :=
  ∀ q : Mask, q.cpop = 4 → ∃ b ∈ f, contains b q = true

abbrev Adj (a b : Mask) : Prop := (a &&& b).cpop = 4

/-- Paths list successive blocks of the selected family. -/
inductive Path (f : Family) : Mask → Mask → Prop where
  | refl {a} (ha : a ∈ f) : Path f a a
  | step {a b c} (hab : Path f a b) (hc : c ∈ f) (hbc : Adj b c) : Path f a c

theorem Path.append {f : Family} {a b c : Mask} (p : Path f a b) (q : Path f b c) :
    Path f a c := by
  induction q with
  | refl => exact p
  | step _ hc he ih => exact .step ih hc he

theorem Path.endMem {f : Family} {a b : Mask} (p : Path f a b) : b ∈ f := by
  induction p with
  | refl ha => exact ha
  | step _ hc _ _ => exact hc

theorem Path.reverse {f : Family} {a b : Mask} (p : Path f a b) : Path f b a := by
  induction p with
  | refl ha => exact .refl ha
  | step p hc he ih =>
    exact (Path.step (.refl hc) p.endMem (by simpa [Adj, BitVec.and_comm] using he)).append ih

def Connected (f : Family) : Prop := ∀ a ∈ f, ∀ b ∈ f, Path f a b

def IsConnectedCover (f : Family) : Prop :=
  f.Nodup ∧ (∀ b ∈ f, b.cpop = 5) ∧ Covers f ∧ Connected f

/-- Complements of the listed triples, represented by their eight-bit masks. -/
def witness : Family := [244, 236, 220, 242, 234, 218, 62, 217, 185, 121, 61, 227, 59, 199, 167, 103, 151, 87, 143, 79]

theorem upper : IsConnectedCover witness ∧ witness.length = 20 := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, by decide⟩
  · unfold Covers; decide +kernel
  · have p244 : Path witness 244 244 := .refl (by decide)
    have p236 : Path witness 244 236 := .step p244 (by decide) (by decide)
    have p220 : Path witness 244 220 := .step p244 (by decide) (by decide)
    have p242 : Path witness 244 242 := .step p244 (by decide) (by decide)
    have p234 : Path witness 244 234 := .step p236 (by decide) (by decide)
    have p218 : Path witness 244 218 := .step p220 (by decide) (by decide)
    have p217 : Path witness 244 217 := .step p220 (by decide) (by decide)
    have p227 : Path witness 244 227 := .step p242 (by decide) (by decide)
    have p185 : Path witness 244 185 := .step p217 (by decide) (by decide)
    have p121 : Path witness 244 121 := .step p217 (by decide) (by decide)
    have p199 : Path witness 244 199 := .step p227 (by decide) (by decide)
    have p167 : Path witness 244 167 := .step p227 (by decide) (by decide)
    have p103 : Path witness 244 103 := .step p227 (by decide) (by decide)
    have p61 : Path witness 244 61 := .step p185 (by decide) (by decide)
    have p59 : Path witness 244 59 := .step p185 (by decide) (by decide)
    have p151 : Path witness 244 151 := .step p199 (by decide) (by decide)
    have p87 : Path witness 244 87 := .step p199 (by decide) (by decide)
    have p143 : Path witness 244 143 := .step p199 (by decide) (by decide)
    have p79 : Path witness 244 79 := .step p199 (by decide) (by decide)
    have p62 : Path witness 244 62 := .step p61 (by decide) (by decide)
    have allPaths (q : Mask) (hq : q ∈ witness) : Path witness 244 q := by
      simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    intro a ha b hb
    exact (allPaths a ha).reverse.append (allPaths b hb)



/- Every restriction through a point covers the triples on the other seven points.
The local lemma uses 35 Boolean variables, indexed by the four-subsets of those
seven points. Each of its 35 hypotheses lists the extensions of one triple. -/

private theorem bitBound (x : Bool) :
    ((BitVec.ofBool x).zeroExtend 6).toNat ≤ x.toNat := by cases x <;> decide

private theorem addBound {x y : BitVec 6} {a b : Nat}
    (hx : x.toNat ≤ a) (hy : y.toNat ≤ b) : (x+y).toNat ≤ a+b :=
  Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add hx hy)

private theorem boolWeight (b : Bool) : (if b = true then 1 else 0) = b.toNat := by
  cases b <;> rfl

private def sevenBlocks : List Mask := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120]

private theorem seven (x : Mask → Bool)
    (h7 : ([15, 23, 39, 71] : List Mask).any x = true)
    (h11 : ([15, 27, 43, 75] : List Mask).any x = true)
    (h13 : ([15, 29, 45, 77] : List Mask).any x = true)
    (h14 : ([15, 30, 46, 78] : List Mask).any x = true)
    (h19 : ([23, 27, 51, 83] : List Mask).any x = true)
    (h21 : ([23, 29, 53, 85] : List Mask).any x = true)
    (h22 : ([23, 30, 54, 86] : List Mask).any x = true)
    (h25 : ([27, 29, 57, 89] : List Mask).any x = true)
    (h26 : ([27, 30, 58, 90] : List Mask).any x = true)
    (h28 : ([29, 30, 60, 92] : List Mask).any x = true)
    (h35 : ([39, 43, 51, 99] : List Mask).any x = true)
    (h37 : ([39, 45, 53, 101] : List Mask).any x = true)
    (h38 : ([39, 46, 54, 102] : List Mask).any x = true)
    (h41 : ([43, 45, 57, 105] : List Mask).any x = true)
    (h42 : ([43, 46, 58, 106] : List Mask).any x = true)
    (h44 : ([45, 46, 60, 108] : List Mask).any x = true)
    (h49 : ([51, 53, 57, 113] : List Mask).any x = true)
    (h50 : ([51, 54, 58, 114] : List Mask).any x = true)
    (h52 : ([53, 54, 60, 116] : List Mask).any x = true)
    (h56 : ([57, 58, 60, 120] : List Mask).any x = true)
    (h67 : ([71, 75, 83, 99] : List Mask).any x = true)
    (h69 : ([71, 77, 85, 101] : List Mask).any x = true)
    (h70 : ([71, 78, 86, 102] : List Mask).any x = true)
    (h73 : ([75, 77, 89, 105] : List Mask).any x = true)
    (h74 : ([75, 78, 90, 106] : List Mask).any x = true)
    (h76 : ([77, 78, 92, 108] : List Mask).any x = true)
    (h81 : ([83, 85, 89, 113] : List Mask).any x = true)
    (h82 : ([83, 86, 90, 114] : List Mask).any x = true)
    (h84 : ([85, 86, 92, 116] : List Mask).any x = true)
    (h88 : ([89, 90, 92, 120] : List Mask).any x = true)
    (h97 : ([99, 101, 105, 113] : List Mask).any x = true)
    (h98 : ([99, 102, 106, 114] : List Mask).any x = true)
    (h100 : ([101, 102, 108, 116] : List Mask).any x = true)
    (h104 : ([105, 106, 108, 120] : List Mask).any x = true)
    (h112 : ([113, 114, 116, 120] : List Mask).any x = true)
    : 12 ≤ sevenBlocks.countP x := by
  have hs : (12 : BitVec 6) ≤ ((((((BitVec.ofBool (x 15)).zeroExtend 6 + (BitVec.ofBool (x 23)).zeroExtend 6) + ((BitVec.ofBool (x 27)).zeroExtend 6 + (BitVec.ofBool (x 29)).zeroExtend 6)) + (((BitVec.ofBool (x 30)).zeroExtend 6 + (BitVec.ofBool (x 39)).zeroExtend 6) + ((BitVec.ofBool (x 43)).zeroExtend 6 + (BitVec.ofBool (x 45)).zeroExtend 6))) + ((((BitVec.ofBool (x 46)).zeroExtend 6 + (BitVec.ofBool (x 51)).zeroExtend 6) + ((BitVec.ofBool (x 53)).zeroExtend 6 + (BitVec.ofBool (x 54)).zeroExtend 6)) + (((BitVec.ofBool (x 57)).zeroExtend 6 + (BitVec.ofBool (x 58)).zeroExtend 6) + ((BitVec.ofBool (x 60)).zeroExtend 6 + ((BitVec.ofBool (x 71)).zeroExtend 6 + (BitVec.ofBool (x 75)).zeroExtend 6))))) + (((((BitVec.ofBool (x 77)).zeroExtend 6 + (BitVec.ofBool (x 78)).zeroExtend 6) + ((BitVec.ofBool (x 83)).zeroExtend 6 + (BitVec.ofBool (x 85)).zeroExtend 6)) + (((BitVec.ofBool (x 86)).zeroExtend 6 + (BitVec.ofBool (x 89)).zeroExtend 6) + ((BitVec.ofBool (x 90)).zeroExtend 6 + ((BitVec.ofBool (x 92)).zeroExtend 6 + (BitVec.ofBool (x 99)).zeroExtend 6)))) + ((((BitVec.ofBool (x 101)).zeroExtend 6 + (BitVec.ofBool (x 102)).zeroExtend 6) + ((BitVec.ofBool (x 105)).zeroExtend 6 + (BitVec.ofBool (x 106)).zeroExtend 6)) + (((BitVec.ofBool (x 108)).zeroExtend 6 + (BitVec.ofBool (x 113)).zeroExtend 6) + ((BitVec.ofBool (x 114)).zeroExtend 6 + ((BitVec.ofBool (x 116)).zeroExtend 6 + (BitVec.ofBool (x 120)).zeroExtend 6)))))) := by
    simp only [List.any_cons, List.any_nil] at *
    bv_decide (config := {timeout := 90})
  have hn := BitVec.le_def.mp hs
  have hw := (addBound (addBound (addBound (addBound (addBound (bitBound (x 15)) (bitBound (x 23))) (addBound (bitBound (x 27)) (bitBound (x 29)))) (addBound (addBound (bitBound (x 30)) (bitBound (x 39))) (addBound (bitBound (x 43)) (bitBound (x 45))))) (addBound (addBound (addBound (bitBound (x 46)) (bitBound (x 51))) (addBound (bitBound (x 53)) (bitBound (x 54)))) (addBound (addBound (bitBound (x 57)) (bitBound (x 58))) (addBound (bitBound (x 60)) (addBound (bitBound (x 71)) (bitBound (x 75))))))) (addBound (addBound (addBound (addBound (bitBound (x 77)) (bitBound (x 78))) (addBound (bitBound (x 83)) (bitBound (x 85)))) (addBound (addBound (bitBound (x 86)) (bitBound (x 89))) (addBound (bitBound (x 90)) (addBound (bitBound (x 92)) (bitBound (x 99)))))) (addBound (addBound (addBound (bitBound (x 101)) (bitBound (x 102))) (addBound (bitBound (x 105)) (bitBound (x 106)))) (addBound (addBound (bitBound (x 108)) (bitBound (x 113))) (addBound (bitBound (x 114)) (addBound (bitBound (x 116)) (bitBound (x 120))))))))
  have hh := Nat.le_trans hn hw
  clear hn hs hw
  simp only [sevenBlocks, List.countP_cons, List.countP_nil, boolWeight]
  change 12 ≤ _ at hh
  omega

/-- Insert a new point at position p and include it in the resulting block. -/
private def liftAt (p : Fin 8) (m : Mask) : Mask :=
  let low : Mask := (1 <<< p.val) - 1
  (m &&& low) ||| ((m &&& ~~~low) <<< 1) ||| (1 <<< p.val)

private theorem subsetLength {xs ys : Family} (hd : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hx⟩ := List.nodup_cons.mp hd
    have ha' := hs (List.mem_cons_self : a ∈ a :: xs)
    have hsub : xs ⊆ ys.erase a := by
      intro b hb
      have hne : b ≠ a := fun he => ha (he ▸ hb)
      apply (List.mem_erase_of_ne hne).2
      exact hs (List.mem_cons_of_mem a hb)
    have hi := ih hx hsub
    have hlen := List.length_erase_of_mem ha'
    have hpos := List.length_pos_of_mem ha'
    simp only [List.length_cons]
    omega

private theorem restricted (f : Family) (hsize : ∀ b ∈ f, b.cpop = 5) (hc : Covers f)
    (p : Fin 8) : 12 ≤ f.countP (fun b => b.getLsbD p.val) := by
  let x := fun b => f.contains (liftAt p b)
  have clause (q : Mask) (choices : List Mask)
      (cert : ∀ i : Fin 8, (liftAt i q).cpop = 4 ∧ ∀ b : Mask, b.cpop = 5 →
        contains b (liftAt i q) = true → b ∈ choices.map (liftAt i)) :
      choices.any x = true := by
    obtain ⟨b, hbf, hbq⟩ := hc (liftAt p q) (cert p).1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((cert p).2 b (hsize b hbf) hbq)
    exact List.any_eq_true.mpr ⟨a, ha, List.contains_iff_mem.mpr hbf⟩
  have h7 := seven x
    (clause 7 [15, 23, 39, 71] (by decide +kernel))
    (clause 11 [15, 27, 43, 75] (by decide +kernel))
    (clause 13 [15, 29, 45, 77] (by decide +kernel))
    (clause 14 [15, 30, 46, 78] (by decide +kernel))
    (clause 19 [23, 27, 51, 83] (by decide +kernel))
    (clause 21 [23, 29, 53, 85] (by decide +kernel))
    (clause 22 [23, 30, 54, 86] (by decide +kernel))
    (clause 25 [27, 29, 57, 89] (by decide +kernel))
    (clause 26 [27, 30, 58, 90] (by decide +kernel))
    (clause 28 [29, 30, 60, 92] (by decide +kernel))
    (clause 35 [39, 43, 51, 99] (by decide +kernel))
    (clause 37 [39, 45, 53, 101] (by decide +kernel))
    (clause 38 [39, 46, 54, 102] (by decide +kernel))
    (clause 41 [43, 45, 57, 105] (by decide +kernel))
    (clause 42 [43, 46, 58, 106] (by decide +kernel))
    (clause 44 [45, 46, 60, 108] (by decide +kernel))
    (clause 49 [51, 53, 57, 113] (by decide +kernel))
    (clause 50 [51, 54, 58, 114] (by decide +kernel))
    (clause 52 [53, 54, 60, 116] (by decide +kernel))
    (clause 56 [57, 58, 60, 120] (by decide +kernel))
    (clause 67 [71, 75, 83, 99] (by decide +kernel))
    (clause 69 [71, 77, 85, 101] (by decide +kernel))
    (clause 70 [71, 78, 86, 102] (by decide +kernel))
    (clause 73 [75, 77, 89, 105] (by decide +kernel))
    (clause 74 [75, 78, 90, 106] (by decide +kernel))
    (clause 76 [77, 78, 92, 108] (by decide +kernel))
    (clause 81 [83, 85, 89, 113] (by decide +kernel))
    (clause 82 [83, 86, 90, 114] (by decide +kernel))
    (clause 84 [85, 86, 92, 116] (by decide +kernel))
    (clause 88 [89, 90, 92, 120] (by decide +kernel))
    (clause 97 [99, 101, 105, 113] (by decide +kernel))
    (clause 98 [99, 102, 106, 114] (by decide +kernel))
    (clause 100 [101, 102, 108, 116] (by decide +kernel))
    (clause 104 [105, 106, 108, 120] (by decide +kernel))
    (clause 112 [113, 114, 116, 120] (by decide +kernel))
  let candidates := sevenBlocks.map (liftAt p)
  have hd : candidates.Nodup := (by decide +kernel : ∀ i : Fin 8, (sevenBlocks.map (liftAt i)).Nodup) p
  have hhas : ∀ i : Fin 8, ∀ b ∈ sevenBlocks.map (liftAt i), b.getLsbD i.val = true := by decide +kernel
  have hsub : candidates.filter f.contains ⊆ f.filter (fun b => b.getLsbD p.val) := by
    intro b hb
    obtain ⟨hb', hb''⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hb'', hhas p b hb'⟩
  have hlen := subsetLength (List.Pairwise.filter _ hd) hsub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at hlen
  exact Nat.le_trans h7 (by simpa [candidates, List.countP_map, x, Function.comp_def] using hlen)

/-- Count all incidences between a selected block and a point. -/
private def incidences (f : Family) :=
  ((((f.countP (fun b => b.getLsbD 0)) + (f.countP (fun b => b.getLsbD 1))) + ((f.countP (fun b => b.getLsbD 2)) + (f.countP (fun b => b.getLsbD 3)))) + (((f.countP (fun b => b.getLsbD 4)) + (f.countP (fun b => b.getLsbD 5))) + ((f.countP (fun b => b.getLsbD 6)) + (f.countP (fun b => b.getLsbD 7)))))

private theorem incidences_eq (f : Family) (hf : ∀ b ∈ f, b.cpop = 5) :
    incidences f = 5 * f.length := by
  induction f with
  | nil => decide
  | cons a f ih =>
    have htail := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have hcount : ∀ b : Mask, b.cpop = 5 → ((((b.getLsbD 0).toNat + (b.getLsbD 1).toNat) + ((b.getLsbD 2).toNat + (b.getLsbD 3).toNat)) + (((b.getLsbD 4).toNat + (b.getLsbD 5).toNat) + ((b.getLsbD 6).toNat + (b.getLsbD 7).toNat))) = 5 := by decide +kernel
    have hhead := hcount a (hf a List.mem_cons_self)
    simp only [incidences, List.countP_cons, boolWeight, List.length_cons] at htail ⊢
    omega

theorem lower (f : Family) (hsize : ∀ b ∈ f, b.cpop = 5) (hc : Covers f) :
    20 ≤ f.length := by
  have hi := incidences_eq f hsize
  have total := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (restricted f hsize hc 0) (restricted f hsize hc 1)) (Nat.add_le_add (restricted f hsize hc 2) (restricted f hsize hc 3))) (Nat.add_le_add (Nat.add_le_add (restricted f hsize hc 4) (restricted f hsize hc 5)) (Nat.add_le_add (restricted f hsize hc 6) (restricted f hsize hc 7))))
  change 96 ≤ incidences f at total
  omega

/-- The minimum cardinality of a connected (8,5,4)-covering is exactly 20. -/
theorem exactMinimum :
    (∃ f : Family, IsConnectedCover f ∧ f.length = 20) ∧
    (∀ f : Family, IsConnectedCover f → 20 ≤ f.length) :=
  ⟨⟨witness, upper⟩, fun f hf => lower f hf.2.1 hf.2.2.1⟩

end CC854
#print axioms CC854.exactMinimum
