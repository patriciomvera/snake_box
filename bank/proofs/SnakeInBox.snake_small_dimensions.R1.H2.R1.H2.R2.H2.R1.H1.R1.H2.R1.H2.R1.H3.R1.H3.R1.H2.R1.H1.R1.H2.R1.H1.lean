import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩


end Wedge
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold CertH5.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 18143619768329)))) (.fork (.fork (leaf 18143619751945) (leaf 48929945329673)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119309428007063)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410)) (.fork (leaf 15944730714125) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 34636696870927)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56627600613383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258023) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 44535120437257) (.fork (leaf 57730333745221) (leaf 48933166948361)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 128107132035209) (.fork (leaf 128107668906121) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 121510062301381)) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (.fork (leaf 121510062301325) (leaf 130306155323533)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (.fork (leaf 119311307415701) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)) (.fork (leaf 122610110882003) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 105181121531399715324264476) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 140202833862871) (leaf 123710025162911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345474257)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 61030211084387) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 17114833147)) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (leaf 141304358772929))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4227365)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (leaf 4292945))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4325719) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4243805)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1335435)) (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 745483) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990795) (leaf 16644137080)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 9664159760) (leaf 9664225296)))))) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 136349106503696) (leaf 1335443))))) (.fork (.fork (.fork (leaf 483347) (leaf 1204283)) (.fork (leaf 745491) (.fork (leaf 1204315) (leaf 876563)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 10201030680) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 10201292824) (leaf 10201423896))) (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 14362001443)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925283)))) (.fork (.fork (leaf 942115) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080341044) (leaf 12214296630)) (.fork (leaf 12214558774) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 13825065019)))) (.fork (.fork (leaf 14227767355) (leaf 14362001467)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14228676692))) (.fork (.fork (leaf 745539) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 15772221512) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 15772254284)))) (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (leaf 136354475212896)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 39730249820) (leaf 39864483934)) (.fork (leaf 39998783592) (.fork (leaf 4964915) (leaf 5046879)))))) (.fork (.fork (.fork (.fork (leaf 5128809) (leaf 5210739)) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 5964495) (leaf 49666531917)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 51277341265)))) (.fork (.fork (leaf 51948511827) (leaf 6341373)) (.fork (leaf 6349397) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa310f18879d416ca17e304fa87a8a61b308010500831843cea16750bc0858d42ea20a3099acccac42ffd2359865e8205c142e0c3b049d820ec1a2e0cfb0543825f4129209c31b788316274b30801054a8ee64120217d51fe482eb42f5a16eb0f7582fc42e16088b056d8346c494208d29dccc2004134a08bd0bff831843cea1eeb04f58222c19160d1b0ba585d6c179a17cd0fbe836042fc60b65049848a66100209a5045e85ffc3dda0a9d04ce82e742f3a1edf066f87a7c2c7e0b4d050582b0c5fd2221906de8244c152a0bcd048d8346c2e16088b058585c6c3dd63fc90f3a8c86618c20900910cc266c1b361f9b0b858222c131616eb048d87c6c3d163aa897f4c5ffc2cc6095305ea82f8c175a0d5b1ef4c5c2c2e352de984d2836942ffe083105dc8f3c469921eed054e82674173a179d0f6f8337c3d3e163f050582b0c63923b690b318254c17aa098305d68296c2d16089a9db4c3004117a17ff06de8266c1b361f9b0b858222c13160c4b0b7582fac1236165b06ad8306c3e361e8b1c548d2a47552094d062f8ef2412761e3b067d82a1c17322da9056085f54190217ad0ba085bc414912da9840083004120222b1054085a54175e0c810be6824243d620a489d54c20047f9209010b4a85f343d021e749a54ceca4127620a89c54c5ffc189a29c905f1482a62ffe36291de485f8c129a0c5e9d94c30043c760cfb1a1482b042faa0c810bd685bc414921eb10f3887f34162609ae9b14c20042ffe1ea304a68c8a63e2a0bf50be68360419213429840083004120222b105408c904175d3fc9840085f542f5a1ec10b3a4ef262ffe0c7b056b85ac4156220810bc882544448229c98f318357a639309a5048982a54179a0d1b04458376c1666178506c2826bc4b420bae9a64c5ffc7b120c4d0466833341abe0c5f0f4f8798c4a92384910d885a8c198617eb04f18222c16b5254984d285ffc3e8609d506c68206c18360a1b0b858222c13160d5b0455826ac17c608651224c59642fb138498400822f473a20dbd06cd87e6c1116098b060d87a2c3f1a1f5104804f62618020b491a30824ec3c760cfb044382a1c2e2e1e4904a48b8247e121f211b7883204153209410638828242d620dc90fdd8822618761efa9f84c2004180208bd065e8316417321ffd0ba0825f41902170305608e74452130dbd1884c24043f36098b0f454b82610020c0104d2822f4197a17ff055e835f473a2097d1b788e18418b20b9905d782d0c1b8609c30ba087a7c2c7e0c8105058361415820d09048087b7c161617ed05a985c2c13b60d329b78c3004197a0c990fc1832042e820a589e78c2004180209a5045e832f417d22f1105d782c9410320c1911588e74412020b0b0f8582a2c3d16170b044585a2c13160beb04ed829ac2f561f9b06de835f443623461049d878ec19f61707054385c5c7c621e4904a4831641732097d0b7885d0413860c8106f4858fc1a120a7906c287b7c2f720b530502486c62ffe0c4d04668333418be1e9f044a8cac62d460df49158c2004134a08bd0bff87bb4153a0b9d0bce87b7c3d3e163f05a98282c1b0a0ac306998276c1bb6170b044582c2c13360d1b04808aa841b793e31860082694197a17ff0f1d833ec150e17170f248252418b20b9904be85d041686176906e18270c190209af0f4f858fc1a121e8505058344c3dbe17ed05994e74618020b4905408e94468c2093b0f1d833ec19021e4904a48348418120ab10fdd829ec18760b3b0f7d8235c1c2e0dc9104089d4610521f3c9da8c32f42ffe0df50406825343e221e9f0b5887eec18f60c3b049d8345c150e097d1328c370c18b13a51845e85ffc189a08cd06668357c18be1e9f0f31832547b220beb0bf585c2c1116099b05ad836f4198616a304f14f646180208bd0bff82fd41bea1f110b51836f41b36088b060d87e341b1a09510f6a822c43dbe1fbb063d892461876093b041d833ec41230c810684879225e230801045e85ffc17f235a112708e18412760ad7104088e84189a08cd06668357c18be1e9f0f318d78414020c951ff087a0c3e060d8d040d85c2c2dd60beb063a85a0417e93fe1845e85ffc12320a2b071585c2c11160beb06cd8d3841be935e18400822f42ffe31210be0828643f1a081b060d85c2c11160c4b05f58366c19221ff51a70c5a8c1b7924e184d2822f42ffe1eed04ce82e742f3a0cdf0f4f858fc14161785056182c4c166609db06ed82f6c2e16088b06458266c1a361e5b0bad82f343e2a0a950f51836f42cc61ee29a30c2b5c410223a09c30c300419f60a871bd0825242e820b989bd0c30043c760cfb0640824243c9123a1863d837ec142e39a09ad0c26bc4b4338a104174e6862d6221a105584c6863d0217cc90d0c2d242e7a1f3d0654828a41b913aa18b8582faa55431eed04ce85e7419be163f06ca8928612260bcc9c50c2d241b4a17c50bb48cd0412760dfb04c387e1c3f8e0ad704ac8820419b20c1505c887c941b912921861d820ea62430801045e832f412021f0b044587b2c1c561f1b0bf8824642e0616830f41831b43dbe0a9d0584879243ef60afb061d82cec1a2e168704be831643ffa0b989ae0c26942ffe08450b618366263830c010f1d833ec3c92094904848eb063ce20c809560c2d24190e1687061d82cec3df60afb06e4828243c9130c184d285ffc3e720bd897a0c26942ffe1f3905ec82e94450133418600832f43c760a8704a385d1c2e2e0b99052c87e0c12fa0bfd06fc85be43ce20c791920c7c641901224185a485ffc18f60dfb050b82ac41b920ca90b9e8357c173a1f8d0b2687a7a77030c0105a4832f419d20ae904be8345c2e2e1f17061d824ec3e761fbb06fd85cec15623a8186e482b44190132818b2c82f62450309a5059285e943f721e789240c21742ede17df061f882061b4a30010b594bc061b4a16b30fff821742ede0ddf0bef830fc3cee0a0f041787cbc135e0baf0ff087ea42ed20d1905dc85f142e4a0b99064382a1c1876093b046b87f1c182a300187058242c1ae5) (ReplayFast.packedGroup 6 0x388d17b282c2c3e160bb90b858222c1ab609db0f2585aac71ca0b3306688344c159e0bd90f5787e442ed20be90f2285ac41732248d9f02831ea711b08011b3a89fd413b60ddb05ed85f6c3fb6170b04458322c2d16098b05858592c14560ceb042d85d6c1bd6082b04808e39414ea0cd10b1a82f64501a09fd0fc0835a42f120df1048c4a036117a0a13048985bf412de1f5d11fa49fd616660a1306898fdd43d5d23f586d282e2c14960acf12fac2a441b721f91052085ac43d621fbb043d829ec1876163b059d8219c11ae1e67070b882042d5a1ead059e829b43d993f7586d2832f4159e0bb90f2287e442ed217c50b58892143f760c7b061d824ec10760d1705438fc9412f93675855585c2c1ab638e50f374c9d610020a0105d08ced415561eab0b858322c2dd609db0b3587b6c14ea0d330bea8b81415a533b584008875414ea1eeb06f58222c2d160acb0fe585f6c16660d1304898b4d24d6b0801045e8d4d415fa0a950f7e87a54166609db06ed87f6c2e16088b04c582c2c15560acb0435820ac5eca090104bc8b4d610e23bd49a9ac2004117a17ff136a85c2c1b961fab0fb58356c11b609db1df285f8c16660dbd05da8366c3f36088b04c585aac3d1623d5048087e541b9a3bd58bc482f0410420bd891eac200410820c410b4a879e4112539d586518f954722a26d490eac20043f820a2105ec4db562f8217d8936ac22f42c960aab04cd836f455f208390bec828642d060cd106998f89471c93f55845e8b6542e160b0b05558266c5eca2b9506de8abe414ea17d906f585a0c2d1617db06994f9561b4a08bd0fbe833f416660acf06ed836e43f22088b0b58821ac3f76087b04bc830ec2c761eaf0f4385e1c2f8a24f895cac22f41b7a2af90f4185f625b2b0801045e85ffc2dd60d5b04ed8e3941a660b330fbe8bc5415060dbd06cd87e6c1116098b0f2587a2c5eca1e750671897943f820cd0978ac5ffc14ea087505d08bd9419c61f0b04458792c2d560cd1041c4e4562e16165b0f514c4562ff21fb8908ac5f3411253e1585998b8562cb209db0b8587caa742b0dc9060a886143df522158b858f0563e561658960ac30ec3f7534158b7a82232482b093b0f1d4e05617720da4940ac8204182930158bd682b4a402b0d490fec85f641a520cd093f2c5c2c16153be5845e85ffc1ab609db0f718b79611060d329af2c344c10e125e5845e85ffc10720aab0b5585c2c11160d5b04ed8366c3dc60b330fbe836f279cb1f910fdd85ac269cb179106e449396123224489c72c5ffc3cc6164d05f148396108209009fb2c308414e92f65840082e8414c209009db2c3694182a36a51c52833a43ed209249ab2c32f4180627a49cb2c20043d421fa1048048596134a17ff04d482d3412c21f890f3a8c9963f96168b06f54f196117a0c1d0f3a85bac1bd6170b0b458266c2fb60dbd048982cca4f4b0e030b794ee9619021f210b1c4ce961732163906ac879625b4b09a51a5285ffa4b4b09e90f7482492534b1f5b0f1888696131608ca9f52c368c3dd216d89b52c32f414b21f8305cc4aa962ffe0b4d04b08d894784a1e749a52c7ce419720bb69c52c5acc15ba0cf304c64829613360dbc9f92cdbc417312f258f6687cb26e4b0cbd1292825f42e320b99062c87da41b061e590f1c49496197a17550b7482a341bfa0a589f12cdd1417b52e2584a9836f26c4b09a50bff826a412c20b4d0f1848896584a17ca9e12c27ac584b0c8b0ba54d096604a0dda9212c2d34704b164d0b3b4a0962e160c6a9812c222c1a3520258b5985ffc2ec620049be2c2e8c2de527c5853d8a91416760add11e2c385c3e793dc5849d837ec1b9135c5849d833ea4b8b0cbd05c18360c3fe531c5849082ac2438b0da50b5987bec2ff60c3b0f9d82f1c102e1ed7060a87cf42e7a0add19c24e3162cea28c58bad8322c13d520c5864082b442ec20ab09ba2c322c2eb527458b7a82a32768b208906e44ad1616920da50b59837ec3f8e0a17056b8da141b92173d0554820f4182a0af306b949916145e1f910f2f4a916169216b30fdd829ec18760b3b0f7d8235c1c2e0dc906b9820f42e792f85864585f2c10912785849d831ea770b0aa506b94ae162fe60c1499c2c5fcc1ae5238585a4836942d66083d0554835cc182a08d710c2c30ec178d3e85849d8285a5d0b083d06b94da16142e0ad71d42c82043e792a85865e85c5c16ae097d1642c7ccc17060cb29242c37e41a8e1747061d824ec3d0e1f8704ac833624e0b0c0106d2832f410d20c370fbb85a3c149e09f705dc87f8468c20b991f02c24ec150d2e0584008288418420c049d02c5d843dc20c809902c2d241b4a16b30f7d8281c11ae29f89c02c87e41b492805846b8c016187608169002c2dcc3f453ff986008205c46b20c3b04708378475f133f9865e837f410060cb296fcc22f41b7a1635111c8366a53f30dc906b9887e61c123ef98b5285aa25df3080106d08c8624df3163b060b4ebe610760c80957cc22f4156617ff04918598c1b7934f98fff8377a49f309590f6c4e3e613da1ede947cc58fc2fda1ede907ccfee42f313f7985a4836941b520ba906e44ede63df60dfb061d824ec12ae17171fdc832ca4af309a5045e82acc2ffe0bdf0f59836f42cc609e305f182d94126208910f514f1e63ef60cfb061d824ec11ae0a17183cc82042e7920798f49825f27f730cbd0be18270c12f927b9840082694117a0ab30bff89ae412020d5106d0878c416ca17e305f18288c2cc617b306de49ae610020d4904d2822f42ffe0e110488822dc156e163106de82d942cc60be29f9cc32f4102e0a17061d824ec1a2e0b5704be8270c19652d3984008366c3f36088b04c587c6c3d163fc904804b8e61abe36398bff8798c2ea21f8c951cc7c2c11160c1a911cc222c15d53c398f24825241a12243984b883202707317ff0f3185d4413c61f8d17ecc356c6fb3170b040d49f66100209a5045e85ffc1b7a099b06cd87e6c2e16088b04c58352c2dd6165b06ad82bac3d1630d90480835441b42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5f0f3b8317c2d4638389e19c26942ffe0c9f17e9831da706709a50bff87ffc1aee0b5f17e9c26a43cc6175114d282f8a57a721a50fad4cf4e3ffe0ddf066687a7a5ba72cd306af4d74e117a1f7d1f0a4e74e2ffe094d0b518874e2ffe1e75146285f8a6da7082b042449b4e2ffe094d0f3a8cd643dd63cd3844585faa59a717ff0b268e394518a1e749469c5ffc17b217d90f31833425ea70d4906d282acc2ffe1fff042e829742cba0873042785dbc1bbe0bdf0bef830fc3e920cc90f59836cc5a461fa90b318cb8c48a53c53958e82aac5eba39629229cd98c510538538b858356a50a70c0106a48369415661fff042e829742cba17370b7b8313c2ede0d1f06ef85f7c187e0cdf0fd487b843eba0c810f1d824ec6d0a1f1d0f6f88a4e13e217ac9e49c20041082178104248889412612893845e85ffc15fa08fd05998f8942fc527138fb58276c3f2a0dcd059948c4e10020d491552879d412221eeb04f5837ac11160c8b0b458292c2e961fcb04988212417920d810b484b04e1a920da5055987ffc3cee3fcd042e82cdc2e6e0af70b7b8213c189e176f048f8347c1bbe0bdf0bef820fc187e1f49066487acc1b661f2f0fd488d0c72852ae38b3c85ee265c71fd5050c8d38c5eba30e29a71c34cc130609db0b858316a61c709530f6f8cc742e160aab1cb187ac446c635bc99b1c33a41981236385098373419be1f5d0f8e8f50a72c7080104d2821242f121fa505e0830e26cc708011431824041616170b06e587dac13b61f950599837345f4528638400821045f46221506e54be8e134a17ff042485e243f4a3ca306998276c17b6170b06458592c2d960aab0b8d85d6c71ca0be3066882ad4187232a385d68306410113ca3845e8354c12a61683040485b2c3d9609cb0b858222c19160d5b04558252c3d5638e506688ca025a47080104d2822f41b7a099b0bcd87e6c2e16168b04c58372c3f5608db04ed85eac3d160d33059989f0c12020841042485e2418ca23d50ffc87ee24f87080105008f1f25787091305998d09417993dc39ef485baa5b870c011b42824ec3c760c8106c885ac43f760a7b061d82cec11ae0e171d424cb0e1b961fcb041585c2c2d16098b06d5831ac15b60deb0fed829d4166617d5068982b4c2f722e0491a1c885466393d439b4287ab41276096692a1c78ec190139438bff896f47b7a2c4317b282ed416161e8b0b858262c1ab61f9b157c82f8a58872dfd144182004134a08bd06de8266c1b36179b0fcd85c2c1116168b04c58372c3f560d5b046d8276c3c9616ab0bd587a2c71ca0d3305998240419a20841062085a54109208930632879e4622a2f409441c2004134a08bd0bff82af42cc628030420831042d2a220304248372c1796082b0b858222c13160dab136a821ac19b61fdb05d288a0411260b329101c26943f4a26d50b858596c3d463be49401c200412020b0b054585c2c2d161e6b0fb58596c13b617ab1bbe87e525bfb080104d285ffc14023dbd1e3e8598c14323e7d044582eac12d608eb0f2d87e546efa09db0fed85c2c13160aab136a820ac64fa1fd897bec2f043f11377d84d285ffc1a660b3306a982c4c1b9a1fb90f5182f143dc626b50bad87e945f093e7d840082694179616ab0fec85f6464fb0bc1113ec7e943f113c7d845e836f413360d9b0b858222c1b961f6b04ed85b6c3f2a0d330599837342f1223bd8f788c8f27b7b08bd057e8d6f64eba0b3292dec2004117a3d1d055e89c74447a0a01145e8ced464ea0aab0b5585c2c111609db05d582ccc1a2617b8945ec2004134a1fa505928a4f414ea0c210bea87e241b96082b0b858262c15b61fdb1c9ec2b4c1a65293d8b75837ac2e16168b056d87f2c2fb61f8906998c8f613e20ad2911ec200478ba170b058582aac43ba0900941ec3694117a0ca30fbe820bc16660db90fc88376c2d62088b043d8346c2c760bcd05d38337c3eba098c90eec3694117a375d053a87bac1bd6088b0b4582e2c149617db05998284c1a2616fd04d782ee43c8a2e9c97aeced742f95375d99ae89d7617b63b5d864585d6c4639335d86d2822f41a660b3305098244c2dfa0cdf0fae8e97411160b8b0525897d4105d3a5d869582d6c1b3238e5164e4f17610020da5045e8362c1896092b0b758356c13b60a751c72834cc16660a13068985bf4135e0d9905dc879145d3a09010f858222c2d562c9c974ec3694105e0a910fc885da42f8a0a410f5889212593b09a50f25838ac15d60cd10b1a82d4c795a09190fd282f624e3b2f6505858ac762e16331d86ad88c7671ca0d5e9e8ec22f4503a0ba117b282c2c3e161e8b0b858222c13160d5b04ed8792c2d561f9b1c72834cc19a20dbd157c85a0c3fb1281d84d2822f454da3f550fd282c9451da3cad04458366c1b7a2af91376829d415061e8304ea834cc13b6170b0b2582aac402926ed8b75837ac2e16168b0b6587f2c2fb61f8906998254c101128ed8400822f452da0a750b75837ac2e16168b05558266c3f960dbd157c87e2414320bc10fec4a5b6100208bd0fea830841b7a1f891336c266c2e160dca9536c2004134a3f2d0fd282c947b5a2fad04cd85c2c1b9616eb1fb287e225f5b08bd0bff836f455f21fd50f718a31414e93dad845e85ffc795a088b06cd836f455f23be50f7185c2c2eb616cb064585f2c13d60bdb1c564f2b63d960bcb0f758376c715b1f89053a834cc1b5a08089f96c2004117a26d50b858372c125616eb06ad8276c77ca0a751c72834cc1b7a0d9b0fcd8222c13161e4b071585aac3d1621d516fc8334412020b5306d682f642f12302d848c87e041b313fcd8400835241b4a08bd055987ffc3e8a08c5066282b142d8a1e37069b823dc19ee088f054787ebc10de0b6f0fb7823bc19de16ef0f7785d24119209b305d9824bc3f5239d5135a8c1344daa170b06e585bac1ab608db04ed8ef9471ca0d330599836f41b361f9b04458262c2d560aeb0f458bd9414ea21d50b1a836b41202244d8bc48e13617620db104494c1361b4a08bd055e835f464ea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff0fc485e2413521e7716b385c2c2dd60d5b05f182ee466ce1e9f044e8304468c2093b0f1d8329c2e2e0c8104be8255456cf1fc3057a4cd9e2ffe094d1389829d25acf178b071087d441abd39678b6e89f1252cf09a5045e85ffc189a0be30bad8322c2f9609eb05ed87e241a6609a90541879dc2cea33d29433c20042ffe2ea7062682f8c1ab60b5b0bad85c2c11160c8b058585b2c19b617cb05ed824041a660b331ffd891325d4f09a5155389a9e3cee09a91d0d4aa9e100209a506d2822f4197a17ff04188cc1c6e8e21c7170a834cc1666168304a98354c14261edf05d78f0542e160dcb06ad8236c3f12178905f187e943d62384d061c82404177216450f858222c3c960cd105268e39418be1e9f044e830444ab63461066f824ec16260a870b8b826bc12fa0ae90fe182962738f1eb105d88956c19bd21c7845e85ffc728e17d9041c85a0c1a6609db06ed82f6c2e16088b06458592c3cb6175b066882f8c149a1ea29ba3c2004155616ab0b858222c1b9608db04ed87c2c73f617889ca3c2d24134a0da5045e832f42ffe0d250fd282c943f120baf06e585f2c1056170b06458262c2c960aab0bad87f6c17c60d330b418254c3fb220150f6f825442c9a0a4d05dc859143d3e0c5f060882274156234610fdd821ec14f6093b061d858ec167617170b538235c174e082704be85bd441020c15062a822341c5227c49983c2694117a2c070b2c8c7ec3f4a0b251bfd8202412a60d3304ed85c2c2c960aab0b8d82eb4106a1e83100a4b01e3e5608ab0b858222c13b61ecb06998ffee12a60d5304044dfee100216cb0f6585c2c11160dcb046d8276c3e1608491cfdc2ccc53f7384d04804c7ee79f60d3304ed85c2c2d960aab0b8d8266c2fb22b9519514f3ee117a168304a98354c2fb208090f558322c13953f7b840082694117a0dbd04cd8366c1736179b0fcd85c2c11160c8b0b458262c1b96092b048d8236c13b61e4b071585aac14d61f1b0b6d832ac2f561e8b069982ccc737609011c26821242f1209a90fd28596451a60805048c836643cd20c41108a4e6ee69761659185d4c6ee10020a21040c8c0525d770c01046b82b5c1876093b0fdd878ec2d622cbb86c883202697709a50fd282c94647a1f88985dc8754567617890bd682b4c10322ae306024acee1002082105e08c3027a77080104d283694117a17ff055e87df46ba608fd0b518af0c16660c5f04178337c13b61f5d0b8582aac2e3609b912ed82b041402345b0f54826a43f4a1e7719da8875467a61e9f142985a745b8525db86d28b74c6a661e9f1d458304410aa1fa9141e49b6e1b86097c9d6dc7f741b912adb85a4836942d661f250452837241ae617fb0f9d87b5a61b70c3b046b4836e178209009fadc36941a8e0b47061d858ec3df608d70be38fde450292d5b8b79835ca6ab72c150b584956e10aa1f5d1b994a56e100208bd0bff828541c2a17ef06668307c3f6e1e630ba882f8c5fb2178c9a2dc22f4157a16bd0f5e826f41afa0af706a4822f4156617ff0fff8217418ba0a5d0b2e87974166e17370b7b8313c2ede0d1f06ef85f7c187e1f4906d988c6c15fa08fd059982f6c1916175b14e487b8a6137093b104dc37ec7ef13f1b8b1d822ea5e37083b0f1d830ec12760817056b8c1e246372bc3066f8c02c1582361b1d0d879dc67a608cd16698e74c10bd361b950d8986e3cee3a1b92598357a543708010600836942ffe08310fd4887ac3f123d6b0610827c43de216a30f6f8a4f418be082f0f8e829d43eba0db90f4f8da145b86093b04f08950a43d70da504158262c3fb60d3305998344c135e0bb90f228e3ac3d3e28bd19614e3ae18020cbd0b4e8304468c2093b0f1d82a1c2e2e0c8104be833a46d493d6b840085ffc3ffe1f8904248308413e21ef1149e829d44f560871068982ccc1bb60bdb04458322c149617eb070d85d6c192217e30f71820343cc6174c93d5c332c1596170b044582b6c1bb6393c96d5c20041b4a1fff070082a045d560ddf0fd48b4aa5d57080106a482694156608c5066285b141192176506b582dac2e160c8b0b25828ac155617cb059582f6c51a61f890424834cc100a302c9695c35241566212b062e8597462572bc3066f484ae139a284b1cb98284c1c260d1319154a8ae111616da9915c20041a920ab30bff8217418ba1e5d0b9b85bdc189e176f068f85f7c187e1f490f4f826bc2d3a25cb042a8872a6b970dc3067a4972e100217ff18a587d7443970c5f1665821241b02080d0bf58222c16b617e305268357a59970c0104d283694179617cb04458322c12d617eb05b582f143c8a0bb906088ed442eca34610592824ec175e1e3b19204c52e18020cbd1b42824ec3c760ca706338259c2e2e0c810f96825f43ec21ecd059a87dd250970d49045e82acc2ffe1fff0b5187df415460b3306ed87f6c1116098b0f4d820ac109209b10bae859743d3e0c5f06088215450793a8b86a48269415661fff059b8217418ba165d0f2e821cc2e6e16f70bb78347c1bbe17df061f87d2419921eb306d987a7c3cee2bc304d48337c2d3a300b15058317c10aa1f5d1b398c82a541708911e054c82e10aa1f5d11f94f02e2ffe0d4d19ac824c42fd6088b05a54c02e10020901058585c2c19960dcb04ed821246bca0b3291f9c269472e60a1306898dccc3d62084906e582f2c2f96082b0b858222c1916098b056d825ac16d61fdb069982f142eca0b250569826b466e63f791b42824ec18ce096717924cdce3df60dfb061d824ec2cce0c6717924e5ce10020b33199987f6c3f02098b1b694d9ce100209a5045e87df4166609db06ed82f6c3fb6170b04458322c13160b0b0b65825ac16d6082b048087e2410920db10f5882f142eca0b250404826b475663f791b42824ec18ce09671a594eace3df60dfb061d824ec2cce0c671a59c7b34115924b38bff8798c2ea21e4d0f1887e346fb20d4a9b99c7ab47a86166710448fde266670b3304fe8376c1116085a9a99c313467a60d49055985ffc70663c330fa6829743cba) (ReplayFast.packedGroup 6 0x17050f21830ca5cff09a506c282d4c1a653a7f84ed85f6c2e16168b05858266c1bd62ef91cd74e1fe461e175a943fc300415621fbb061d820ec140e0c81060485aa2577f0a5315424cefe16920da515a2824ec19f61e490f9485ca42e7a0c151f5fc245c3e760c269b5fcda9414b228bf056c4aafe104e0b3b053d48afe2e520c149e5fc2c3419812cbf85a9821b2697f0cbd057a882fc517f0dfd04be4c2fe3e52173c905fc32f43eea1783057a4dcfe4bbe0c00939fc5f6c16653b3f854f837b42d3d333f85a4820ec3c760c3b049d87dec102e0dfb04a4884fe683e1f3c9f1fc3364125217690678498fe16920cbd0b5985ffc2ec60c730bf982cf4145216dd141fc33643db2203f850185e8a7fbf09910b584bf7e129235c51b4249f7e18020b9d04a4879242e7a1f41064482db43ee925df84a085d0419b129df86d285acc3df609fb061d858ec178e081706e3830542e7a17f30f524b37e1692083b0f1d830ec12761fbb06fd85ac417220dc89bafc2d242d661e3b178d824ec2fba0dfb056b8da14661e0dc89cafc20042cc2321e98afc37c416a61f891a3b834ca6cbf080104d08218412012a5f9fdc8f53a64bf1f7b067d85bec1876093b0f9d8345c11ae0a170fab8abba7f3f1f27065382a9c1876093b059d8345c11ae0a170bab8abba6b3f0c0105a4832f41b921efb06fd830ec1276167b06a3878ec190208690b348df3c2df20d930fb84927e14c60dbc9c4fc321c150e1687061d824ec167608d7050b8da142eae241e998fc200413361f9b0b858262c1a961e8b0498822441201211f865e85cec703e1f3b05e187b0c3e2e097c990fc5e841201221f858585c2c3f152c1f86c082122683f082906e44907e7a9e173c9c0fc20ec3c762f1b061d824ec12ae0ad71ea78da1277df0dc90bee8cc3a67df170b064d48fbe10020d9b0bcd87e6c1116168b04c5829ac2f561e8b048085ee43de20c049d77c7934193d2aef865e836743e7a173d1ea78d3be3d860bc304be4e3be1326097c9477c5ffc61df3825063b483be13161f9b06de4bdbe1762169519e749dbe1b4a0c1505e38209c18760b3b1427829ec2d61256f84dc85c3a72df0d6f04b78c5be10021e750b3a8e6bc2d2a17d518844e9be11fa0c8306de4c9be100208bd110c8e6bc2dd61eeb0b858222c1616171b068d8336c6b5e0dbd0f8982f54179a17ad0b4a827c4120135af845e82af474b139af845e879d42cea0a9505ea836f25d5f08bd0bff8330c3e860dbc9557c3524134a0ab3052e879743cee1f2f06af826a412c224b29057c5bd43d193f2f8600832f410d20c6905cc4ecbe1ae62b2f8f6e8b4ba665f09b906d248cbe12521e911d174b4be147a0d3c9a97c5acc10761e3b061d824ec13ae0ad716ad4b8be19ba163d1317c5b343ed93a2f8bff85d8c12520c5105664f0be61b61f269617c5ffc505e0a770f268217a505f17ff05268c03a405f093b056b4ff3e11ae0d7297e7ccc3c125137cf8600832f410d21669057c4cf3e3cea326504244f73e1baa090096e7c358c3c7135cf85f9828f24b9f0dc90f6882ac2539f0b7306fc4c73e2f220c8c90e7cd1843eea2ecf849d8329a6d9f0bc704138309c18760b3b0f9d87bec14f609171cd04933e2fba0d729c67c36946e9e0c15156d834142d261f329ba7c36942d660825067c835cc13a61f329ea7c5acc196608b30bb98e53e13e60d7294a7c3694182a0b790b824f93e1b4a16b3055885aa414f6083d059d835cc104e0825060a4d13e129235c51a304e13e3e761f169427c30041692083b0f7d8be3e19021e9106e449e3e18020a3b05a3832041a820941057c4b63e16920cbd06e487bec13f60c3b0b1d87dec190e08c7052482e6418b217791dc082e0c19092c8f865e82ac43f760c7b061d824ec15760d27054382a8418b217830b9a4ac3e12260dbc9987c7b741ae5230f8645827ac10e92d0f86e487f141829250f8600832f42ffe17630f1d833ec150e1747054b8320419d21e71052c8da9417320a4906118241417fa09f89807c35342ced200f8fbd830ec3e8d2ff784008db54107127f79b52825f277ef0d4904d282acc2ffe1fff042e8317414ba165d0f2e82cdc2e6e16f704278313c2ede091f068f8377c17be17df061f87d2419921eb306d98c95c74ee0c4d0bf18356c16b6175b0b858222c1916081b04cd85fac17b60d3310bb886c44d4d2177845e836f455f20a83133bc36341abd3a778bff8a7244f6d3277840087e24109223bd14fd4d1de3fb6247784c5820aa70ef0cdd06e44a1de2e1616ea983bc5ffc718a17e29fdbc29646d4a1fc304be49ede100209a5045e85ffc3dc60d5b05ad85d6c2e16088b064582c2c2d960a2b0f9582aac19d6081b0b8d8266c15b60acb0be582cac13d60bdb069982ccc142624370541836f41afa09130b7e82bf41a260d99111b820c46c6e090116e98b6ac146a1fa505a9893926c6f0801050083084637608711cb1488de2ffe1e771f2b82d343ce9243784d2822f454ae3cd7055e8254c3dbe26a70bff820c473ae1e9f0b3a829d4129a171517a98317a73af08010bff822741abe0d8d0426829343ea20c5f1ffd82404738e17889e6bc3694117a0cbd06de835f412260afd06898337c14ea09af0f4f879142d3a3e57060882ee471d63461049d8329c2e2e097d069a8d72a7caf09a50f3b8ea2c135223bd0fc44a95e60ae0da4992bc36942ffe0ca31e9d8fdec2e0616631dcb8c15e3d521fa9130d4fe5e12a60d3305d68f7a413b53b97840085ffc50ce0ac1050082864542e0c2104f882f043dbe2697062682f8c792e0d5a934bc26944d4e28970f4f8d25c792f170b130b4b25e16760e169a4bc5bac2cea33671e294a25e18020da5065e85ffc113a26170b858356c17c60bb906088d1841abe093b0526878ec194e1717062f8320412fa0a5515b34985e1036084d06af4a85e100209a514b389f9c1a6634e304ed87f6c3f82170b04c582aac1056227d061c49f9e117a0a8304a987b7c6bce0dcb0b858b59a6bcf0c0104d283694197a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48d185a485f24145209490f9e8fa1419f55f5186d29dd441a8a0b0ebba8c2d141b49575186d2832f42d664d51252887f8c10260d0f045f8342c2f3a23a10f99824ec16ad4d5185a483694197a0c7d053e85cfc121e0d0b0bce88e8412761e3b067d8792412927601390887eec14f60c3b059d87bec1c2e30bf06e45294616920da50b599784492224b910bfb87c7c1c3e0d0b3d888d184dc42344f049d859c419f60b572fa08792415620b2906e487bec187608170f9e85cf48f2308dd0b96835cc13e61f32a5c8c369493220d0b104082c3c2dbe08d7056b826741876093b1a2787eec3ef61e3b34c8dd8043c914991a34882c3c3c5e16df04ce8d184689e093b3908878ec19f660612fb051a46f6223461049d878ec19f60a873a48837dc2f9e344f0f24859c4be827600ba48c30041b4a409106129a684156216b11fef85d6419020b2105cc50246d6220b91390885ac4689e087b0407858ec19ba4080bd88c7a742f3a080eb588c2d241b4a6911040787a74be8236cf206082ac4182a08a906e487bec53be0c3b2b608ab6ad223179d2fb05244618020cbd063485e3c13ee099d13825784618020cbd04e694d84d4220c690ba7827dc2f3a2704b508c283c1a3e6210b908c2d242f924ec0b108c2d241b4a77e10f178342c2f3a34611b678d13c12760c150f1d833ec3c9276010b9487eec14f60c3b059d87bec1c2e213ebbf0c3004169255e110408235c15ae1ed7061d824ec3e761fbb0f1d85fec156216b11fef82e44750155e185a4836942d667ce104e482e442d621fbb043d829ec1876163b059d87a1c1bce08d70bc387a5c104e0e17060a9cb8418e64d00b970c5accd9c20d7304ac898faf9c35f610bce858fad9c30da50b599df04770a60a0b270c2d241b4a16b30fdd829ec18760b3b0f7d8235c104e734106e457d86169234611a278cefc12760dc9166f833ec3df61e49061d87eecec01536186d287b942c7e4fa1064e8d184dc4250c1049d825ec19f60c670bb391984c2c217f70b6690982c2c30c0105a483694689e60610fe485c04139e17c505785198618020da5058087c3c13ee0c250be282bc4689d42618600836942d66606106fb82894184a0d73152287b4c2fba0ab11fef833b41a420c80b030c2d24689e1e490fe49a684ec014fa1860082d24141e179d1a308db3cdc42344f049d87f2412f6177b067d82d5c3c9269a1055885ac416520d2104a083224719e0af0b4d0c5acc14f62a45059d82bcc478941a1841d87bec75015ea18600832f43f760c7b061d824ec10760d1705438316414b208e90fb4825f419320c80be50c92342d615ca184d285ffc1b9e08cf0f67830bc2c5e0bcf0f178293416260a0b291082ccac1430da52b40830544ede08270b6882cecdd8157218f2c8311c172e4340bd90c205c524243c0b590c7cf454be173cb990c35241566165d050785ec43f995d21860083694197a17ff0bb1823941c162081066b9df042c760c690534821f4148e179716e75788614a61f32b710c235c3dae0c3b0f9d87eec102e17fb1cd0568861b4a16b30b928274c96815221845e85ffc13b60bdb2e10c5c2c1916099b0bad950862fc60be30b518927af0430df10702560863d3e169d066f52086117a7fc10599834cc1a262e24bfe0c22f42ffe08c30ba1836f2ef8308d7056b87b5c1876093b0f9d87eec3c7617fb308054f06190e3f2eb1e0c58ec1bad43c1840b8385c18760b3b0f7d829ecc20155c1842a87d74111945c1840b87cf2f3833ce50fa7567061b4a0e252ba05270618f6450128e0c5e442d6161c19caf825a41b317ec18f3482402bd8308e904be5bb0614f60ab0a760c20a4c40216b0ab60c205cea8166c186a482acc18ba0a5d0b2e87974166e0af70fa4833245bd17cc1aaa0821ec4f8a163b0b6e85e44810164c18b9e87cf43fba3beeac60cc0143df568c18b598235c2fae6a80a860cdd7c3fba2f1aa060c8e84482a5e80afa0c29ec548a0b3b046e88f12ae831edd0b7959d06740a0c00a3a0c36942d661fc7056b92d06f1020c14b9a0c35cc2d4a0c14b1a0ced14178d4341869c858e414860d62b6a0c372c4e260848baa0c23743e795541a2a083002ca837e81065e51506156216b10b688b2ead283385305f1525061706097cb8a0c2d241b4a0cbd0b5985f142ed24441065282a942e4a0dc90f7d837ec2ff60c3b049d87cec190e0d4704a385c5c3dae36a5063c835cc12fa17930b7c511061b4a0cbd060a8fd6c178e1fc7061d824ec3c8e0d17054382e646d4a0a59068c825f418f20bfd0b7c56e06197a1efb04fd837ec1876163b049d8321c148e08c704a385c5c173208790474835643e0a097d0421878e2e3030d4b0f1854606197a0a870b8b8fedafd0317691b5f57a0618020ab11fef9da062da20c80ab40c3694194a1ed1060a8aafc15616a818ff9835ca9503088b05e55ca061b4a16b30fbd833ec1876093b05038235c3f8e16a9060a820f4f1030a2506b95620618020de1047083202e1030ad72840ccc3c6d0960818714830528103080704945fc0616920da50b59838a41c4a24cf069e59c06180216b3054e8dd7c19020c7104a48bf7c3ef63c790f6e830ec2fba3fcea680c7b74167a1f3d054e828f28a030b49063d837ec4b9d6901860087c841a420b38a880c79641a716101860082d24156216b10b6887b445f1d7601860082ac42d620d2104a083202b403164d06af5a8061b4a17c50bb48cd02a4031f910b585880614f62c970f9e5f00618021e4904a4830247581740185a4836942d6617290b52879243ef60cfb061d824ec11ae0a171fffc35cc11ba0d3c9bffc356c2eb6170b064582c2c13d62d7e9effc2da41af12dff86d285acc3f8e0a17060a82bcc167921ff858c831627dff0ac30b1f4bbfe3daa387f1c7249bfe484a17fe9d7fc352415660c5d052e8597445321f2e9a7fc302413a216a89c7fc22f474fe0d3305998254c12260dbd04cd87e6c2e16098b0b7587a2c5aff2ef918b74d5fe2e32097c92bfc5f542ce9397f865e82824110a) (ReplayFast.packedGroup 6 0xa52b374c35241b4a08bd055987ffca6d2085d062e829742cba0b3706278377c49020d0b046b82b5c3dae163f061d824ec3e7659290fbd85fec175e476905ce82a74133a1e9f0f6f9f9a419bd476984a492da43c915b69be00829c41b914b6985a49e5246f415369861f979a41a9208bd055987ffc18ba0a5d0b2e82cdc1bbe0b9d054e826742f3a1e9f0f6f8337c2c7e7e69910c8b892bcd3085d06279e9a29cd30d73046b830eca78166698f248803c19097a698fff920a4e4d20ddea534c2d8cd181726986a4822f4156617ff2494836f413360d9b0fcd85c2c1116098b0b758356c3d961f1b0b6d87a2c17c61ef339d4858fcb2520ad3052e8597419921e9f1fe485fc42f5a1ed506af5cea6d9521e490fbd833ec1876093b0f7d8791c3e8e0de7046b87f1c142e79290569826b416920da505d799aa41b921f2504428305410f256a98be2820bacd530b4906d285acc13927ca906b982294110a0c150fe2821e2f95316b306398acbad95316f13b949e4a415a609ad05a482ebc14125a291bd0824ec1bf61fc70bf38285cec524229159783722ee5309490fbd830ec10767929056982cdc10020c0106a482acc14ba165d05d785eb412120c81054082404186a0d5ebc94c58fcb25309a506c29a222925308bd0bff8220c15060be306ad85c2c10364428a714c5ba4190176298b59837ec3f8e0ad72114835cab4530c0105a485d0418e23dc528c0588a62e825180a114c2d241b4a0a090452837243f920c14aa14c5f74126a16eca214c352415660a5d0f2e899da90530d49045e82acc2ffe093325a48317414ba165d0f2e82cdc3d660db30f4f997242e06088305419bb24a1920be33dc4879241ab616f10b8585c6c2f5965c9845e85ffc1b7a728904cd85c2c2dd60beb0b2d8356c5a7241710bf15bb262e0617533f589dd24a1921edf049d825243c920dfb2ca45cb2612761e3b3b0058b267f720c58a164c36942d661fc7050b82b5c182a3385069e593263f765ea13c64c30ec1a2e3fb8b464c2524919359490f245c3267f7208b2a864c32f43ef616fb061d87cec1a2e1f5727585dd26197a083b0b9d830ec3e7609570f8b93ac296931fff2cc49f62412760dfb0fe385b9c2fce0a172924825243c92714906ef5e52614124a88aca4c300416920d092d445c52618020b4906d285accc7121f4d36248320418120d0906e49192610521fc9069e83054949317f3051e5c926570a0d3ca924c5bec80921f3b0f6187d5c11656c4985a4836942d6609490f24825c418e20dc90b9487ca4182a0d3d3024c2bcc1bb94049865e87dec2df60c3b0f9d8345c3eae097d05e1822caf71308bd0bff9ca2419a6088334a082b6ac7130b49192f90ec2fb130cbd041d85cec18761f3b04ab87c5c69de08b2bcc4c333468c1598985ab9fac43d8608b2b8c4c3004169208d7056b87b5c1876093b0f9d87dec3c7617fb04a487924b5130c81070492a2618e20dc8b944c22f4156617ff06de9922413361ef334a05322616921efb1d6d8c812c91308bd06de87d4c54560d9ab444c20041a9209a5045e82acc2ffe1fff0f298354c16a60dbd0f6f8266c1b36179b0fcd8217418ba0a5d0b2e87974166e0c4f06ef85f7c187e1f49066487acc153a170b044585a2c13160d4b0665824ac3f561f6b0b7582fac1236165b06ad8236c13b61e4b0f65838ac14d60aeb060d8256c2f561e8b0bf182f8c16660c6305099e3c412020ac13af8826bc2f7208930fd885f34e7e20b9504fa9afc43cee64f10b18828c43f4a09c10f6083012d7e30c0119e99b7c2e7e30c013f7887c543cee0c5f04669b7c6a1823ac11a275d7c610020c0105898337c95e20c813b7887a7c1abe0dd505c685b042ce97ef186d089f642cea0dd504b15dbc6196a6cf10bca8317c17ea082f0f889cbc295e3537105a45cbc612e21e550fb48252419823f1b047d5b3c618021f4d12ad94304487164f185a88354412c578f184008300416920a01054087fc4ff624071070c8258c3e5e567105898337c82e21e9f051a82e3412a24571064094dc610761e3b061d824ec3ef60dfb04a4879242ce20e0906e4515c616320d09049a8792415421f7b061d82aeac2e3089105fa505c6100276710f3a85a0417ea1ea2bb38c32543d455671840082694135e17b90449830141a4a0ba5363882e34146a23d518d08f192d8e30951323888204e462082eb238c335c15ae16d70b1d824ec16760a4735008361ca201407194e485ffaff6308012bd8879a418821f81108a55ec63d3235c10bf48d97c72be08d104b19cec6146a0b8ca9d8c3424190163b18411833d2876309491b42820a456896db185a4836942d660dfb048387f1c142e0ad706b982a942fba3805060a9fc041b917eb1865e85c5c16ae4eb184be822cc17fa1f32b358c25f418760d16bd58c7d7410aa1f3d040b8305c1876163b0b5382e9c68295cb1861d87dead9630da50b928346470c2093b04c38591c3f8e1639060a87964184a2ac119d2502c6197a6ad11fdc8240c19654f319f42834f2ee635e3105f155cc64742344f049d859c43c760cfb2fa09a642e66323a11ae287922c6630c0106d2832f412921f7b047d833ec1876163b049d820ec1a2e08bb056387f1c1902097d060a8969419815e31845e879d474de1674bb18c22f41a961f6b0b75824c43cea08fd04fa87e52e4630da50be285da48881423184008aa9417822164b618c5ffc2ec65031069e550c616920cbd0bff85d8c107a0ca923a087964868150318fae82b32c0630d390f1c82c841ba15fd1865e825f41bd236a4bbe8c3004197a0cad04568380ca7a2092905a08383411a953d186d285acc3ee61fc50429577461a8a0da4b6e8c2d24dda20dc90f7d85fec18761f3b040b87b5c3e7a173d23c885acac3a31f5d05aa822b2fda30cbd3d6885acadda30c010f1d833ec3c9209490604890e2f5a31fe3040987ccad5a33fb9052c52b4618020941057887d742ca142d185a483694170e1787061d858ec3df608fb0be383724457e1e48b468c9d441291)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc15068485fcc19020a3b069d92bc42c760b3b05b38299c4c5d65c586008255c3eae0c3b0f9d820ec2df62090a8e2c30041076086706b3832042d9a0d0905765db16197a0dd3297c9731412f97ac5868b85c5c3e2e0c3b049d87cec3ef60dfb0b9d9a322b98b0c933a0287cca998b0cbd0b59837cc2fe650c9045985e0c2dd968c5865e87924b10a66b10fbd5831671f20cdea062ddce4fe8b34f9060083694b08a0d010638825243ef608fb067d85bec1876163b049d87cec1b760de7068b8235c100e0dd7063d87f1c3f4e0a170fab830548532724528a2c2d241b4a16b3063993fe42da60aa5216494924145216dd352287f4411616a458bff85d8c15997245865e85acc1ae61edd04948a13ce88a644504be5d116192633f90b7959116f9520dd329248e8bab08b16b3390297e1418e64ff90b6997c6414e27cb8afc2d6414ef0a5884a7c2d92143f5977858b599ce146f420b09049d85f9c142e0ad71d975ce16b50a4e850f6e93612870b2c85065e5f61619020d3d1802820ea9b0b498506848ffe413867505069e82cec3fce0a3ca4c2c300419025185841d85cec18761f3b06438255c9df14e858b599bde41ae61671046b972c412915a858b59829c412921f7b047d830ec2c761e47046b82d1c18f20d730b4987be2c90b171b0b858246af10b20ef0f4556216180216b30f2487dec19f616fb061d824ec3e76083b04338359c1bce08d7050b87d5c19020d730f6e834f4147a0dd3368287ccc152616ccb682c374c166a0aecba82c30041a76168706408326418b15905865e825f4e6f20d17058b85c5c3e2e1edd061d858ec12761f3b0fbd8205c17ce0dfb0b9d82524bbd21e48b902c32f4177a4ff939bc8324c3dba740537f487ccae80b52f919fc85bcc6a5e09d706eb82f5c1876163b049d87bec2cae08fb23b492be412914ff985a4836942d660c733c0c837cc13e60c150fe38309c12761f3b067d8245c12920829069e537e616920da5224c830548532094904148da1493f3093b38fcc2a1c2e2e6af8b0fcc2f1c3f8e0c3b049d8345cb5f14ef98f8b9a2e2edf366690f5255be615f616fb059d87cecf1715af985439abe616ae68b8a57cc7924b2921e32a97cc300412ae1f57061d87cec107616570b7d832043c920d090484878cab1f308b30bab82cec2d0e0c58a87cc7b0c11660d4304ab830ec192d6f79865e85acc1ae67379046b82b5c177a0c3b049d8215c577d7379860085acc1ae608d7066b82b5c1876163b049d87dec3cae1e3b1bd09a1e4fd6169798fff83134cf7241793bcc8367a82f30cbd0b599e9e43d86707906f98590c1ae63c2f067a5e9e618020cbd0b59825f41786707906f9835cc11ae0cd7056b830ec2c76093b0fbd8795c3c7637a1343cc7924a7621e32b83cc3004a49208b33ec4879242eae0c81045082cec154e0cf4b3dcc3004197a1fff3bcc8367cab7209d706eb830ec2c76083b06ab83204be7246b904be556e618020cbd2f5c825f43d8646b90640820ecfb120c3b0b2187c9c19e95eb985e197ce46aca1757057a82cec154d46b98bff87ffc1a6a1ec3067a8329c12760c7b0b58968e2f97309492e5cc7dec15f616fb061d82cec3e760d173c5cc5a1c3eae68b9865e8fee4816208b3062c8790c12f97f3985a082b52be730c9305e1832ca9e731643047a5dce61b4a5f9904a487dec11f60cfb057d830ec2c76093b059d87a1c1a2e08d7040385e1c168e1e670f4b8375c3f8e1687060a998e42c7e09a506c285e141b4a0baf04d785c9412b265410417598e6109e163f261c8d3e2b4730d770f2682d7a94730cbd0b5985ffc2ec61ed9066c823cc407d6c39851c82562987309a50bff90a64189a4259201c5e0e61b4a16b30f6e835cc154a09592dac87d3a8073091f055985ecc1a920da5055985accd9b21e5d059b82bdc17be6dd90f6e85b741ae60aa504ac96d64105d6dd98bff824a485921f1128ec8317ca2b20d333af48a24c2d465d58a8ecc5ffc3e9a08cd068687a7c3cee16f3050982ccccdb309db05ed85f6c2e160c8b0b4582c2c1336175b06f58bbe4b9b377310bf15b36611de5f59049490b24b1b2166f052882b3ab1b3625905998284cc2b216f30f57837e43eb20aceafacc36942d661edd0b6e835cc154a0959056796d6616920cbd0bff85d8c3dba0a292aac880fc19b15d598bff85f8c2fea3cd305ad5556616920da50b5987b7414520d730f6c82a9412b15159a9108357ac2b308bd065e85ffc14260b13068985bcc12de0ca30f5685f8c6aca0d5b04be85c2c2e0620a4b12cd48843cdd42598f9c832e41b4a16b30f3b820bc3e5e0aa505c88bf3af0b30b3306998344cebd148598bff87ffc129a0b4d0b2f947041aed5f998f58829c42ce24798bbccc5ffc3ffe164d05af51e662c7e4b9904d285e14135d4b9986a482acc18ba165d066f826bc16260b331a1287f32eb330a9515e155666166e0af7066f879dc3dbe38ff0f4f52666e42217770f2687d7ac3330da5063d87e1c3f8e08b1066c828e418295699ad1482bc2cd331fc3136d51a662d660a17056b8ba141a794a998600824243e4209390f5250a662d661f7b067d8f1e41876093b0bf98235ca101449985a487f1c184e093b0f9d833ec122e68d0b04cc2d243f920e2917ef57c6616926319049d90b2410520cdd04a4823ec2df6163b0f9d8315c3eae5e20b18cc33ec14ae0b5704a495ba43e654d1985a483694a232093b067d879242e521f29060a8fafc1a79511985a4836943f8e0a17060a82aa41a794e1985a483694470a7419049d833ecdda21e490b94830542f8e0c270b1d87cec15ce091706ee834f2e8330da50b5987f1c15ae7340bc0cc2d24fd6250c9049d82524105242c8b00cc5acc1ae67fe9846b97ba419ad6fe985a48255c16ae1f57061d824ec3e76083b0f7d8379c142e16fb04a48792410525de9aca48b4badbd30c010f9083222ebd316532ee885f7ccdd145e985a4879243ef60c3b0f7d8219c1ace0dc90b6687f7419d95ee9861d858ec102e0be7169755ba62ce2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda50b59838a41c4a394f069e53236169216b3041487f241a7a42c904f99db14f951488d85a4832f412921e490638820a42ce21fc93902825f43d86530d061d8289c3e4e0957056a93ce41165530d860085acc10761efb06f39652419021f210450924341a7a0a3d05f9827cca1f1490d860b8285c2c76093b07138329c15aa08f4b706d82649bf14e0d8400822f4c382395f06de826641b321fe93f605283618020da5065e85acc3eca0df306b997ce412fa43850b2187b0c15261773047a9fce41251480d8fff83134c5ea0d3f32fa8367cf9720c0105a48369418e208290fe485f24c3f20c1534bc8345c3e2e0c3b0f9d87dec3e4e173b0f2483204114263b0b2fac2d241b4a17ff0fff82534169a58f50b2f835dc3f760c7b053d85e441876093b059d8345c19f6082704a4831c410521fc934bc83052c5eb609926fc9e6d2f9eb0da5387a83094105d4cf587118348c115e0b771c1c85d7af1eb60310600563d6189a4858b47ac380c2ffa0cb2b87ad0314fe8a7d351a7c9e5d4faea1671066e825245fbe1f7b047d830ec2c76086704038389c3cce0c570f669df42faeb757504ef85a7c183a08debabad15d43f3e09ed0b6f515d62fda3b3ebcbadfad416920da53b3a820a412921f7b067d830ec127608d70fe3906d2eceb0b4906d2832f42d6617ff0bb1976d43e9a6bb5355a83054178e17c70fe38309c1876163b049d87cec1af61efb0f438311c1bce17870f4b833ec122e476904a4879241a7a0c890be4828f417e60c733480932d2d76b0da50b598235cffd20c3b05e38205ce4915db586d2912643e7a0c15040b830ec11ae6ab4bcdac36942ffe0c4d224c830548532499904a4506d6d56a0c14bf5ac59c419ba09490fbd833ec1876093b06f38285cf95242c8b55ad52d412921671295ac58fc3dbe0ded066f5f2d619ea1f750bfe82b52996b0959141f94cd2a96b0b4906d285acc3ef608fb067d90a641876163b049d87d343d0e0de70bc387a5c142e7ca906b990b24154a0a29066e82564947253358be7878bc1bda1fcebe9ac36943ffe09ad3d62934548caa0d0905849bf54a06a0c1506ef85accf06a0c7104a4823ec19f6163b049d8201c3cce0a173a1a948d43dba0cdd06b9837ccd7a952358600824a41a7a0b410bb6825b4115a6bd4ba1ac5acceeaa565506f9835caf06b16b328929bf941ae61edd308a540d63f8e4125049d831c419f60948b7eac5e9c3f4e0c3b049d820ec3df60cfb2ca482522d7ab67010fa694b542d6617ff0bb1835ccdfca1edd0638825243ef608fb067d82bec1876163b049d82cec3c8e08070f4b8315c1bae0a170553831e412520d3d042889e3c16da532504318314c2de552d586d285acc18e60aa52892831c412921f7b067d82bec1876093b059d87c1c10ce0d67216485a1c5c5e1e3504ba82a6418b14f5594ad82cbaeeab16b321aa831cca24a0c7104a4833ec127634f9216483374b24943558b5987ffc1ae66fe506388252411f60cfb057d858ec12760b3b04038799c1bae1fa70b43959541a7e0d9f358a8307415bd5655a14c87b74465d465586d285acc2ffe17630f2487dec11f60cfb057d830ec2c76093b059d836ec3d0e0c470f238271c10ce0d6704038389c3cce0c5706eb87f1c3f4e0a170b4382a9c182a34f9214c93254db2a0d7337f287b7418e20929062887a44f32a0accb6cac5acc18e617f32164833b419ba16ccbccac3004197a16b306b99bf943dba0d0106388374412520b410428835043cb26c95057694c9411ea16cd04be87ab43f060d830fc9824e410f276f8b64ac25d414b14c958600832f42d6617ff0bb1837cc1ae61edd069e879b41ada47150638824a418a21e9105a082b3411ea532524a051c56f22a59252d8ac59c4efa16b158600832f42d660d7337f2827741252646506a089fda9a2b08d738c4830ec1a1245158fbd87922f22b1edd3a0a984543c9208fb31e097852c22b0c01068485db4fb095e158600832f43ef608fb057d90a641876163b059d87d3410760e27055383204126a532504be82b54170608f4ba0ac32f42ce20949047d82bec2c760b3b0f338375c2d0e646504be82e0c3c860c58b7f2c30042d665ea50f2487dec11f60cfb057d830ec2c76093b059d820ec3d0e0c470f238271c2d4e0d6706f382e5c11ae0807058382d1c1c4e0ba70f338375c18f61fa70b4382a9c19020d73357282acc123e163f0bd99c392d5cb08bd055985ffc3ffe0e230491824fc85326b650626832d4126a16e328e285d6c139a0c8b0b4d82c72e1cb084f065e87ffcff4a6b6506cf8307415be167104ee9919412fa0b35061e85bb2d6cb0c01065e85ffc2ec61edd214c9a5941252167128e282cd42e42097d04588d594e24a0accb4b2c300416920cbd0bff85d8c2f9258650f2c9f194a38a0b350b908328412fa0d63049c87a94ccd208790bc985bcc14060df8be32d9194bfa21f930f5685bcc3e1a08d4b232cd59417261eacbc32c7e4c3df158658bff85d8c14a20b910566541962ffe0a6304ea83632ff4b0d49045e832f4156617ff0fff832d4126a51c504e6859c413ba0b1d04948326c15361f110b858222c133617eb062e879741bbe48d1299287d34189a097d062f87fd42e0634e0bf52c595412f95ea5860082d24197a16b30fff8342416120c8138c4820ec14761e3b2578835cc1876163b049d87dec190e0a270f938205c13ae0dc704a487a9410527b25069f82b7c183a0d9f2392825f43f860a5905018240c2de547258b8c89942f64b0d3d1b4282db4b24a1f4d369254c96197a3565047a82ff41bfa59c0b692d54946aca75258fe1823d2aa4b0cbd04be82b541b8608f4ac92c58fc19be0c1d0f4f5c496134620aea892c5acc1be66e24a092c3004178e24910fe35b8961b4a16b33a12879243ef60cfb061d824ec10ce0d670fe38285c182a17f3067685b3469f20cdd069e5d09618020b490fff834241902083b2578830ec9f8a1f7b040b82db412920829069e8377a9f8b0c0106d285acca38a0c3b0fbd82f1c3c92) (ReplayFast.packedGroup 6 0xc093a1e83204165a083b051d85cec1876163b0f9d8321c3e4e0b270f8b832f48e4a097d045a9d492d2fb0c0105a4836941b921efb04fd837ec17f617fb061d858ec12760b3b0f9d8321c178e081705bd8291c17ce1e3b1bd08361c3dae0c8136f483484a8fb787d19d28305288fb083506c65e1f61b4a73bd0b595a1f616920da50b5998ef49c7a756d06e487bec13f617fb061d858ec3e760bc7040b82f9c3dae0c1539dec2a94913a3ffeb1dec2d24197a16b30bff85d8ca97a1f290b9482ca4d57a413d069e8205c182e0c3b0b1d820ec3d0e0c4705cb82b1cf8021e590b1c824941a720a4306398358ad57b0da5065e85acc2ffe1763060a93864178e0c73061d87a1cae4154bd860082d241b4a17ff0bb1837243df609fb05fd830ec2c760b3b064382f1c19ce081705dd82dec148e0dc705f385e5c1b0e1e592a9e830542e4a0aa50644834849532472506b1554f61b4a16b30fb293ab4f1ea35cf069e524f61b4a499d0fb2910f4105d413daace93ab4f80229210673538f62d660d71251e9bb44e87a093b057985b1c12494a3d85a4837243df609fb061d858ec198e081705f39f672e87b0b490f9493cc4dda1443d85a4836942f8a0a2521ae825c48bba6fdd06e49bb4412764698b7eec3004197a1efb06fd82fec1876093b059d87c9c2cce08570f1d8319c2e2e0c810f6682284825a08f50f9682ff410a545dd860082d242d66163d05969d3741b921efb04fd837ec2ff60c3b0b1d824ec3e761f270bcb8795c3fae1e3b1bd087b5c19020d73045096d7411ea1ff312e2858cae9bb0c01065e8282418126ed10640824ec10760a3b0fcb820dc8e820c3b0b1d87c9c3cae5b5d0ff9858cc2c8625c5047a56d76197a17ff0bb182d8c4b8a0c43047a50d7618020b49065e85ffc2ec6525d27568339c15ce16e70f73830ec2c76093b059d87bec3d0e0d270453825ec1376084706cb8372412b20af12568830242e821f4123ce5497618020b49065e85ffc2ec64b9d0f94830248d320d3d049d8205c182e1e3b0b938329c1876163b064087a1c2f0e1e9704a085d043e82095923cec5b642f460bbd06fe9e2b2973b0b4906e487bec1876167b2b4c5f6762d660d710492831cc11ba2d2eaacec5acc15e64ead04928279c3e761ec6a4cec300416920da521689aa74182a0bc70fe3830ec1276083b0f7d837241812622906405aa761692172906e487bec13f60bfb061d858ec167616bb040b85a5c17ce0d8704ac92274f05a0d3ca44ed29242d65709d85a487dec11f60cfb057d830ec2c76093b059d820ec1b761efb050387a1c188e1e470fa38349c10ce0d67068b82e5c2cae08d70beb822ec3d76178705a382b1c3cce0ae7044b87a5c18ae1fc7050b85a1c154e0dc9330e8213ccdd9661d8600832f42d660e090fee834f493da756d046e9d0041ae64c8933f68d3fc190209710f2a9807412fa633112d287944ffda0bfd052c580764b8a1e35047a5ffb6197a097d319887ba411b21fc3058159fb618020cbd04ac82f441a025429049a859443fa608330476825f418f20a2d0716830b411ea1ffd06fe827e42db20924a4f6c36942d6616cd22f493ab41bba08ed060a831cc3c6a56ed8f92828cacddb0da50f66929b4bada42ed2576c3294a8620c153176d3ab41a7942ed86d285acc12b2656d207693864182a4d190f92823ccd45a0c2f3436826943c5e0d850667503b61b4a08bd055987d949d5a0d3d234c82f74107a0825043c8e5fc99ea09a53436916b42f0a0d850b57575b69cda656d34b69d5b69c3208dd268c595b6134a17ff0b8f8282c9ea9696d855987ecc134a0da53436858fc105e17853736c5f14135d4e6d86d285acc194a54311a7f830541a7a0af326d6529b6134a0da50b5985ffc19722da506db83294a86234ff23a0830541a7a0c7326d693ab2d0db0c0106d2832f42d66762d0fb29a6b48b5a0af30b1e93ab41ae64dad060485aa43c5e17210be2904b411ea087912e298cb412fa0bfd0556536b618020da50640825c4c55945ad86d291a64144a1e2eb4d6c26941b4a17ff05059dab49d5a469905128209490594eadb02485acaed5b0c0106d285acc8e5a772d06b9820f4b15a34ff064098ab63caa0aad2a568214c2f8a08f90f2883302a95b0cbd05de82ff4f15b08b5047a562b61a920ab30bff829743cba0d5f0f97879dc6c721e632796da5041035772d8b5987dcc15e60caca396c30041ae20971043c832041812082f3196c30041b4a17ff0bb1828948e827281234c820f413a21721059082cb411ea170512e2858cc94d1412d865e879541aea16552716dd41412f9762d85a483694182a1f2505549d004c4596a2d8600928e415b20d410b28588b6134a17ff0b1f87b7c1abe0baf062f94ad414165221173f5e0b6105e4a391b9f85942905b53352e5085f3aa05b0b4904d285ffc13927cf506058282c1aca480d1a7c90f342c7d7bcd85a487f241c520c2933265cf36197a0dfd050182962879b6e0d2fc69d13417be0af70f4f835242d9260cd24e695be4129169cd92bf82402939b0b49065e87ac418e216710fe49c81412fa17033b66c3524117a0ab3062e829742cba1e5d04278247c107e1edf066f9831444320dbd054a85f3412360b1b0b858322c1616171b0ff58e96443621e76b066c2d24197a4d15281a989341b4a16b304a487dec11f60cfb0b7d830ec2c76093b0f9d820ec1b760d6704038375c18f61fa7050b87d5cfe020c1530a687b741ae64cc5068494512c29b0c010b59834f4859217f33a2295954a76268c4b326c252411f60cfb0b1d824ec100e0a173f80824a2c49b0c710fe49c814cb8a097d06e99c322e89b0b4906d285acc1a2e0b173d62830ec2c761f7b05e38205c17ce464904a457e363e9a758d068b82c5c2e2e1f17061d858ec12761f3b0fbd82f1c19ce081705f3837ec2e76094938a487922eb1b0da5244687dec11f60cfb057d85beca4920c3b0b1d824ec16761f3b06f38235c100e0e270fe38285c154e1f57294683054941a0c71264654a361692))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2080a6e9c5cec709e097caae9d9324132208b0a2e9da34c194a4740ace9c32f412fa3fb90b8c963e2a3a71f29051e5874e3df60dfb3f69c30ec12764ed2b769d9b4c12914ed386438255cada71717345c59b4eb6d20b48a369c2d24dda2167106e45ab4e80a6093b067d82d5ce0a562d38be99fac285a7093b0f1d96202b9a70b49046e834f43fba0dc90b389ef34c8c978d3867d8329cf0a568d385a485acc1bf60a17056b83724661e0d3cafa9c22b412da1648a7a9c3004197a1e3b05438329c2e2e097d105f8370c19ea0d3504a18320411820858aea9c269417121e650bc45d54e2ffe0dcb0be587f2c2e160c8b0b458266c2eb60deb2e6c5854e169272930b595f94e1772502d38615b94e18020b493f589432412761e4904a4837ecd4a7167104b89c94e1b920c0906405894e197a489336299fa9415e96c538600882fc91261e55067a9114e1a6a0c80bc29da64c12921e490b389ac0ae0a709490b389b742c0a7489306595014e169216b306fd8285c15ae36850b9e8237419ba6292bdc9da64c1692325f1fcf9864c12921e49049d837ec142e36850b9e820a43e520dc8b2c9c78d4126a097d04aa83202d3270c01067082f8419015193849d9864e2e2e0b5726495fa4e12fa5e9385a485acc1a2e1717061d824ec102e0dfb056b8da142e7a72938b6e82b74c5272e8506e450a4e1802211f2e49c7d8413c20c80a649c32f4912659890659833d415ea16430701825f2912734ef065e5c24e117a0d3305998254c561d7f13865e85acc17a609d33b89c25f419260d72b389d6c4c101e081d046f56c4e1bda0e1d060752c4e17620900b989c2694135239650fc450c4e18020cbd044c87c649a274e2904be5d44ea906601306268ad1412761e3b067d825243c927a1305a4836942ffe1f650b949704c1b920b4d06a688714113d7a1385a483694a4260c1519df98d02a42760610bff89bfc75de0c76ae09c2d241b4a17ff0fb285ca41b921efb10e2830ec3f767601063b8253414ed60138b1f9004e134a17ff05059c70cf7c6084f0f4f87b7c2fda7ce2bdf1c3004169216b33d629345495e242e30fbd833ec1876093b0f7d8281c1ace17d70fd38285c568a0dc9070487f74e8020d3d0b54823741ae67ae3361882b4416620c8104b89cb8af5c70cbd0fe987fcc188616ecb971c32f412fa1f55319850b8e78720c00be71c3524134a17ff041f98f0ca2c608b9048f87b241a920b4906d282acc14ba165d059b82bdc17be1e9f04179358c1b926d633ab685f14135e785904ed85f6c2e16168b05858266c2e564e0cb6b1c7d74f7454d63860087bec1bf60c3b049d87dec3c7609490f24835c4be4551638f4f8247c1a921ec9060083524169209a506d282acc2ffe0a5d0b2e82cdc15ee0bdf3d519c30c3eba1e77065c95a8cf7460dc90f7d827ec1bf60c3b0b1d824ec3ef60bc7040b82f9c3c7609490f24834f412e20c810684938f48f47489d060a5ee8e1b4a16b3376893464e87a093b0fb287924130e1647050b87e5c8d321f7b047d834f43ee60c3b0b1d8357c3fba543104338799c3dbe1ecd0f9787cb42e2a2efeab51c2d241b4a44a33de15ea8e169209a506d285ffc18be63230f3b832e4105e44a306e49d5b42f8a09af336c9e16289470c010f7d837ec1876093b0fbd878ecd40209490f2497c8e135e09710b789e164190237a104ed83424175e170b0f6f85c6c16a61facb191c3004169209a506d285ffc10620d5f04179108c1b921efb04fd837ec17f617fb061d858ec12760b3b0f9d87dec190e0bc7040b8291c17ce1e3b35008361c3dae09490f24826bc12e264fd064087ce41a120d210f90951f43e5d442384d2836942ffe6ed13ab6824ec2f8a0a2504d7993f43e721f2f0f689b2c4db620baf29e187b7af7870dc937689346412760a25234c54f0ebd862e7eb1e1c26942f0a0d8505a483694175e09af18e0824ec1bf61fc706e487c94ad520c14b8e1c2acc15ee17b333218213ca9855ec38f6a82004117a17ff04ed85f6c2e16168b04cd8212c1bd608750b3a83254112a0d6106de8270412a60a631a715530eba867d75048f87b7cbe8670c305ef95662e18708cd15a29ccc4689e27c5396457d0e1a9208bd055987a7c18ba0a5d0b2e82cdc17be0cdf062f888643e2a2bc321a1c36f417aa3f96aea1c300416926e43061d87dec12921e490f58838241a120dc906fd824ec3c760c810f389649497316e4385a487bec140e5e8306e45990e134a16650bc283614109e0c0105a4836942d660b37048f82f7c3d3e0cdf2c92826bc175e31c1049d837ec120e1fc70b7382b5c568a0dc92f41828243e4a1edf0f24830543ef608fb0412830ec2c760d73234c820ec3e8e08bb041e93ab4c30616a9046682434181a1e7706af8cd8c6ffe38e50640827443e5d618386008a53c3ce23240af41c3004197a0e090fee879248bd21f7b061d8349c10ce0d670b2b85b3411da1643364185c843e696c8386d285aa4700a56ecaa41c32d4156617b328415e20e197a0a870b8b946048e4a5ec0a841d880c568a093b0f1d825ec2ef60cfb049385c9c194e09490f249540cd6070c0105a4825c4dda20c8106e4822843df61f75061d82cb48b815503860082d2482067603064082bc418120dc910e287de4a3014103bb0183004197a0c8104509f2d2ec070c01068087d04417e1f75045a83824161259492c6089f7ac4070c0105a4831343e9a0ccd384e825243c9260030704834241b920dfb049d878ecb4520c80b001d24f4d0fa577d30fe90b44d3fa7141060082d241b4a16b33c7e85ca418124e19268c8305411e60bc70be3830ec2c76083b0f5d879ec19024ad10ba082762d3fb0b4906d2828242e4a3a14b0fec36943eca17c5060082d24d9fa78fd0f94830249efa0c3b041d87bec1902174128c0824ec3f8e16e7050b9b122d9fb0b49050483464b7020dc8b27ed4884f0b144fda95a92e62f1fb0c0105a4837243df609fb061d858ec2cf60b7b05788340419114f7d86738205cc5d9577d8600825c4d2fa) (ReplayFast.packedGroup 6 0x9e2b775c5e74c6554eeb860a85c943e4a08a504ac837241ae60ad905388a73ae5d708bd05ea9e214ab9542eb845e85ffc2dd609eb06f585c2c1916168b04cd85d6c2fb60dbd16f282f8ae1d708bd0bff9cf2c2dd65c2104f557daec71631c1101788202eed70da504ce98e2c12167daabdb5c36941a160b45376552dae15060dbcb9b5da8acce81536b8400821d4bad65d58beb5d99ac1b495d6b8b4083704ef554d6b8fdd831ec1876093b0f7d833ece315596b8b338799c12ce0c3b0b1d824ec10761efb047d85f1c182e766b8b739dcaaacd71e9d3459599ae2f8a6540a335c3004169216b1055882b441a420dc90be48292284d70da5068585e74cbe661f930e994614c5566c2aa235c300416920da50f808344416220cb70b5b87adc1a16179d2d955beae18027433065e5deae10020d61110f824028f5717ff0bb1858e41a72171906b15ceae3ed20991066c58eae133a718aa1d5cc36c3f757dab860082d24197a2081046b82b5c3dae0c3b049d87cec3f761f7b06438599c10ae17fb04a48fcbc2ce246d306b883724122a0b150fde85cbc3da208530558878f43e5962ab85a485acc12ba0d5d0f9b8293c163e1fdf051f825dc1a7a0817050b830ec1276083b33a09c7e281570da50fc39df4c184a0b910f6c5dcae18020b490f2482524d8926c0aad95c22c44f0a71f8a595c7f848395732b8b8b8fee4f365632bb2f994614c3a65c2aae95c2d241b4a0dfb04c38591c3f8e16e70bf38285c3f2e4e2b209583724c2570ca52a18504ae16920da504e4830948f454e2b86d285acc9fa60d3d063982a9491660ddcb515c78ec405e702ab915c7e9c159a4052b115c36f43faa0900be15c7f0412015c2bb0fc9b0ae127616e7050b950ae18020b492c4092f2ca05a1e4936249c94ae057083b0b9d830ec3e7609570f8b9b72adf9709570f8b9812aef970b490b5987d74bb6547cb8400879d42cea1e951ee752f2e2f3a5cb8b9e5c2004117a1e750b3a82254192a61cab6e5c7a747f72648abae5de7cc116555cb84008bd94d39945cb84008bd943cea1675044a8325452da0900b0e5c3754fd9541cba8169d44afd9709d5148457b2e13aa0dbcb765c3694819664c9372587b44194a08b13165824ec150e171729259c52ac5970da504838261c2c8e1fc70fcb82b5c84960c15041d85cec2eb20c3b0f9d8321c3e2e6ad0b065d892c5ec940cb85a483694c9926e4b06e483094172208b10b689c52c12760c0704c387e1c3f8e0997056b9a4ccc3320c15041d946143ed26c393c1c830ec3d3a179d0b3d8f8fae2970c010f1d82a1c2e2e0c810fb49ab42dc970cbd0f7d837ec1876093b064385c5c7f726ad1062c823a46afd524b9fdc887fac4973aa105855092e18020b4906d290e2c154a0c150612837243da254310b54822c4aba60b591dd25412e8d320dc8b025cfee4e915404b85a4836943f220cb10f6885bd41b920c250b6e824a43e7a168d06468368c125a0cd4b1c5d40b48025438b85a4836942d660d7323a082894194a693306e45162ec9925200bcc5c32f49ea61fc3068182bd2e31746d304a45462ea05a5482b0c5c24ec3c766a8abf45d0a4c7f3e519311d053a2e18020ad73be0824ec13c21f6112a156a2ec2a6173cb545c300416c216e1064054a2e14c60d5eb145c2754a0ca1675143b8206ad917783306e45322ea0ca0dbcba45c22cca9176df306595922e116679f306595e22e6c722fd91c725a22e1b4a17ff05a182b0c19861f431757858fc13360d9b0fcd8342c168a170b04458262c18960d4b06e587eac17d6091b06ad8236c3c960c1b0f8d8256c2db61e8b30f98283c2f52179d2f0582ee42d721e773f05cb8e43e5d5e0b860082d24cbe6093b06fd82b5cbfe658812e5c87924129216f10f58965243dbe4c0b352998312d817167139295302e10021fad0bd68594c3d6a17d5045985f3412021757066f82a0416767505372957fce1076173b061d87cec12ae1f170459832cc2ca679f305098337cdbe61edf306282eb43d6a0bccb6f9c32f42d661ed306e99dc4acbe71e3b2c409c7e2f3e70cbd0b5987a4c1526097d0b69835cac3e7080106d28bd94105e09b927b987aa43f5216e51fbc879dc3df60dfb1b12824c41876093b0f8882e1c3c7648f304808360410921eed050e87fb419be79b30f6f523ce180217ff0560993c419020de30fb48328c13b14f738400826941b4a17ff30d99e1cc3cee4c73062f8357cc4e641b3066f85c4cd4e60ca30fb1836343f1a1ed50fe087ad43dbe0901046882fd4f3660d8105c0837643e22093b04248261c3f0e0c6504ac835e4dcda1ed8b539c20041bea1ff50bc083242c4e717ff0bda836d41bea1f6306c6531ce3f2208cd1c0f99d04c99216b0bc39c2004169209a50b59826a46c4a093106af82d441202331f06c08317c10920a1d0ff68337c3dbe79b30fae824ec1bf60a17056b82f5cbb670d3d0fee85f741b920d733f8082a4c6f8979b3865e85c5c16ae08b306598374c40f161b3bf598357a8367322904005face3dda0c9d0f6f87b542f5a0bad06f88234a8d6709f125895eace12020b5106af5aace176217cca559c26941be21f890bc487e94176217b111f75b2ce703e674134595d2cee3f2093b063d822c412a20b8d06af5a2ce93f23460a459c3094182970b3bc7a830943cb160b3843b833343fdd7f3384ab85d5c18760b3b068b954caae670c3b06438289c3e4e0a59047a87da415a9733386d285accc3f20c150712835cc11ae7ed3056b5d4ce500a1f3caa99c5a1c7f7241333568964ce86260c58b499c300417226199045887da4ed01413384ab9e324dc655e33854395b4adc670c0106d2832f42d6609570bab830ec167609c7068b8235c2d0e0d73062c829641c4a0c150f529d0ce163217192689590ce10924a81068d5e0cee10216b2ac19c2d241b4a17ff0bb1837ec2c8e1f9706e48358c194a1e38a7e9d174c1b4977d385a4836941bf6164706e4832943da20d38a5e9c255c3eae0c3b0f9d820ec3df616fb34645b74e9a2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3de906e55471e197a0bbd0f21837a411f21732b763c36442d621fbb043d831ec1876163b049d85a9c1a2e0ba70f4b82a1c2dea6d4735685731e18020cbd05589162c3f76087b063d830ec2c76093b041d85a9c1a2e0ac705d387a5c150e16f51fdc9ab4418b26d4706408326412fa0ae939e68340c151a088d0bc882b74124a64e0b6a3c30042ffe176306c88949411820c8d054682b743f45494786d28208c168a08b2b0a3c36943fca208121d5832c2dc8f0cd5060185a32ec8f404b0f68879642d521639068c82222d48f55c105d39c91e4df21f3ca923c2d5cd5f56247af498fee4d9657c478bff82534b0f56c4785a487cf45b860817070b830ec16761efb053d9211e156216b105688d392c08f0b4522c587d3c9382093b27c3c78ec150e171735688fee4df560c58adc3c235cef820c3b3ce05ce1e2ffe164d06ea859d2870f0b490b5983274c9816d87860887a3a9b0f0b490b59837ec142e3f7904ae835741279698786d283514d90d7187bb4390f04aa825c8734d05fa1e18020cbd057a9964c19e97687aaa09f304e42227c4a343c3694197a6707324382f941b861fc33f4958a1e1b4a17a906a287922b90f16dd0f9e5b21efc0e518aa643c329cbc0d7487856b95c1aa90f4dd306405921ec7f654fb10408235c15ae0c3b049d87c9c2e2e6f7aa043c7dd43e4e0ca7061d824ec11ae570790409f5eace0f54fb248351c1e2d66168f05278353c9cd14b0785a485acc12ba0d5d052787f7c147e0a5f069e87d34102e0a17061d824ec10760d1720835241efc0e7d7b2f49824ec820f0ca7207d5f81efff60da4af03c5c5c81f56e078ba29d9ea9c0f65f330fc9874c97965185049d87924129216e70bf38285ce2916207860083694197a0cfb044382a1c2e2e0b572f199fac43c92097d065985ae4120608590f9082c1415317ffb8ff28820411ae0ad7061d824ec3e4e717aa3fdc7d7410aa1f3d057a8bb3c142d73fb8bee87f74d91563fb8fa697a4cfaf654fb049d8329cdef575fb8b59832cc11660a931ca75e7ee169216b30bee87f741ae60dc905499670283f70d550f965fbee10761e3b0b9d9dd241876093b0f9d8255c15ae1f172a455abee3eba753336e55cbee3eba08550f9658beedbe608d70b6b830ec16760da704d389d12a9f71e3b178d824ec1bf60ad730a98da1291f760fb06d25c3ee10aa34bf3d58583ee128a6ed2a07dc32f4b6f6669937bdc3004197a0af5067a8315414aa7b7ba229825f2b6f7517b06005adee134a0c45048e88c4aa6f70b4906fd9412a86f70bd31c775f5ee1bf60a17056b96a2c6d09757ba8c598e2aaaf716b3050b82b5c7ffd797b9a30824ecd2f70ca738bd525eeb9260c00b8bdde62ca301517b857085f841901417bb51596202fcf717690be2921eadcf71ed306b9539eef0662b44bb3dc847cf725567b840b8285c1876093b0f7d9a9ee19f663aaa53dc20ec3c76173b061d824ec3e760957056b87c5c91267d8906599e7ccdbe65d2aac3dc247c109e43baa43dc36941a321725060a82f1c3f8e0c3b049d8345c150e20f8abddca0941b9567bb8f7d837ec2ff60c3b049d87cec12ae17170f6b9b72a87776dbb1a7c5f6ee3c76674138a55b6ee1a9209a5055985ffc10ba0c5d052e859743cba1737057b85bdc189e176f068f85f7c187e1f490f5996cec10160a0b0b1f982ecbfb60da50b509bd6c997617a90fd48283c12c21e76a65dc3694b1760961050785e742e8a632aac5dc22f4b7b60da5050785d1484d560bb86d2822544da6609b36ed85a843cee0a0f0fd485d141772426aad9dc26942ffe623b291d822e4aa7616a3044a89b4c2fc6395f3a9dc9f941ab5553b845e85ffcbfb6395f058587a2c2e16098b06ad87e6c17c6528b06de578ee2dd61eeb04f585c2c11160c8b05858266c3cb6174b0bad895e44f71523bb7ad940eac47709a506d285ffc3d5217a90fd48283c3cee6ddb065c825848bb67553062282e1493b5503ba06d8283cdbb67bdb2fedc22f48fb616eb0b858206c13367ddaa3eddcf2c1abd7bdb845e96f6e5eca1f0b0f458222c13160c1b0fcd9f76e1b7a506506af5b76e2ffe16a3044a89b4cc1960df4a2edc26942ffe0cb904d493faa93b717ff296d87c54192a56db0b3a9406c2e160d5b3b1885f8aadb716eb04f585c2c1916501b0ba58c1dc13ea0930a96dc20043cea2aa50b7587bac2e16088b058582b2c2fd60d1b066d985c43e26090105e682f0410e25d52a06dc369415120d453bad5bd6e1b4a4f5b84dc820baeeb709a506d285ffcee360831065c820bcc136405b20ad8342c2f3a65f3049d837ec3f8e16e7050b950ac1076173b28c2830ec3e7616a104ab87c5cdd35415b84d2836942c7e178506c2826bc175e17c50bb49716cb1026a012fb5824ec75fe0ad70b9289204e4615c5b85a4836942d66083b0f1d830ec12760b8706a382f1c1bf60987056b892049dd5405b8400822f42ffe729b0b5096204e1d6083b0f1d85cec1876093b0f9d8255c15ae1f1712409ba6c2c7e42eb0f3a859d4192a501b0b858352c1ab617e305f1827d4bc620c8305188b4e43f822df8b74dc5e74d4563fb9066f832cc3e2a0a130f3a9aa6e179a30250f755ca6e1b4a7c9b0b1f8342cddd57c9b84999106cc7162081046b82b5c3dae4d15061d824ec3e765599384dc7dec2ff663aab04dc5ffc2d4608951369837d4c4962ef8bb8dc26942ffe1e770ff0909ac2c7e651b0b51822544da60df50bf58222c3dd6536b0f9c85994eed6312ab28dc2694117a661b0b3285e141b0a09af05d797dac133a0a9d066f87b7c44320dbd17f48bc02cc37441b31c58820411ae0ad70f6b934541876093b0f9d8357c3dbe1f7b0bfd97b0c8ed22e7f05d75106e117a099d054e8337c3dbe221921a15406e100208bd05858266cc4555feb84dc82b3adfd72c1f049853fae10026deb0b75827ac1bd6170b064585a2c1616174b0fe58d89412621f8904488836adbd708bd0bff879d42cea73cb22e587c54192a296d05859cbac5bf2170b06418356cec62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1699368787c0411020d11058885c4417721fe10658911ac3f76087b063d85e141876163b049d858dc1a2e1787054396fdada1f09a53607824cc2f0a0d85068f87f84189e0da53f2982a74133a1fe106d282acc177208730f5982ebc135e4a0f1287824ec938266c10f975283e18020d01048487c64aece2c8f05688b63ad81f0da505dc87f84aea1540f850782694188a098505c28e054f7ee7ff7068f858fc189e6246bffbc300416921f0104408344416221eb72d1b832c2f7ef173735fb56fdefad60a36b5fbc58fc135e1e9d064e8347c189e5ef72fdb987dc3dc267412c3b820ec147616dd061d858ec102e0be7244e82cf2c3ef458b376395d9cb0ed5ef785a483694b9ee72f733a0820ec3c760c3b049d82f1c1bf62d0eb97bc2d248b166ec72bb3956dc1b915cf785a482724d1ee5cc722c582ca4dd8e5e771aad9cedad1ef0da50b5987b84ce82083b051d878ec1876163b049d87eec3ff60c8705e38289c1b4e081704ab8231c2f2e1fd7056b83054104a17c5325b976dc1ae60cb1041e87b44175e0cbd0bff85d8c13a61ff305428290c16c55e7785a483694b0ee55b727db837243e520b292e6399d0410761e3b061d824ec3f761ffb064382f1c144e0da7040b8255c5bfe64b7060a561de18020da50fb297edc6b3e17612e6382c848f8d5fb786d287c94175d4fb785a483694ab6e0dc939db830ec178e0c150412976dae76f083b05038235ce8ce67411f27576de3f760d0706438255cdd6d55b786d287bec1bf60c3b049d8341c190e0bc704ab878ec2e2e0c1533a09b2dadd6f0c01106285acc14761e3b0b9d858ec12761f3b070382b5c3e2e0d73041e85aa41a626cb7bee39ab447f7251c71dc0592de180216b3379b8320414761e3b0b1d824ec16f60ad70f849dcdc1ae56f3786008348463897737860082d242ffe17630f9482ca4156209210640828ec3c76173b0b1d824ec3e760b7b07038291c2f2e1fd706fd8261c3d4e1f1704449d91c7f7209d30b9987fcc11f20b63044c85e62ac6f0d490b6485cdc2dee4c36ad1bc7eec18f60a7b061d824ec16760d17046b82d5c1c2e6b20a61bc26942ffe48970b9c87ce41a3e0c4f065e85acc10ba65d7059185c8c3e4608a304b985ef4195e26450517902ac12761e3b049399d042d62087b0b1d85e1c174e16d90b4682a343ed21f5d066a5975ed5ae176f33a087b8410761e3b061d824ec3f761ffb05138369c102e0dfb0f5382b5c187e208104179012c3e5d6ad7b96b830fce9ad72d7860082d242d661ec504e2837142ce6525706975d35e94ce5b873fb38820494ae48d73c2b87d3a91af0b4906d2832f42d661f910b589839c3f76087b063d829ec1876163b049d82cec3df60a070f438311c2d4e0d17045d879ec100e1787056382e9c150e08270b7a9aa5cdb2e0add0b6e87d74c2a6095906b9837242d4a72570fb48fa94e75616d904be83394161a3b64a52bd811c1b497257ba339ea5aa4af16cf0fc885ac43f76087b061d858ec10760c4705cb85e1cb12d7857bd909299cef8249c1049d878ec1976097b054385c5caa8271870fdd821ec1876163b0f7d8281c3d0e0c470b538201c2f0e0ba70b7a820bcdb2f0b4906d285acc3f226a97056e85b743eba615306b983724154a1ed10b549ea5c6e4a1f690672831243c8a09d904788f2faf52f6167143f87e72d52f0c0105a4836942d660c8d059e85a3417460d73041e83724184a09290fa0824b4aecd5897a3d59ceaced014897842e835243d920da5310b8202c17ca1fe506858382c121665170b5085dbcea2e2481068f9cc5e169208d70f6b8baec18761f3b0fdd85fec908d75178f2791c1aaa2f167104945945e15ee0c4f0bb78347c2fbe0c3f1240858fc11ae0ad70f6b830ec12761f3b0fdd87dec3c7617fb33a0974845d761f2f23358efdc141d621786a482694156617ff062e829742cba0af7062785dbc1a3e17df061f95f9c9ace0a0f0bce826742c7e0cdf05059d664b402441aabf3c3004134a0da50bff953ece90e5e93049d833ec150e6ee70b5082ee4d88e7187307385b742e1a0d9113e28320415620b2106909a71cc50e163f05078282c58256ee78600836941772674136239c61cc1ce16dd0f97836444f8a0c810558834841642628734e38283c134a17ff0b1f8282c77ed78e78b3a91f2cbd9568e78600832f43c8268f5066a5839e2d62396736235fd9e102e0e17061d82cec14f67c66abb3c5e442d621fbb043d830ec2c7616a7071382e9c2dea0cbd0b6e85e44dc8e31cea6b3c35243d92084f05ef9e59a8acf753b04f15e59e1a9216c9055985ecc894e64670f4f5859e18020b4906d285acc10761efb05038235ce8ce0c8106e4835cc2e123ef8a533c7d9c11ce0c3b049d831ecf8cf0ab10b589b19e1b2217913a33c300483420b48b233c3524134a0ab30bff829743cba0af7048f87acc1b66163f05059a69cc94e73a7066f8357c2ffe164d31458f194152a2d22b9d3c22f42ffe1f1d0f6f8357c2c9a1ed50b3a8c1dc1bd642eb0b4587df44e7d59a79dfb87cbad34f08bd0bff8bd9416161e8b0b858262c1ab608db04ed87e6c1a660b33315387b7ce1264821044987df4b40217e2b153c22f42ffe1f1d066f8244c1b7a08832d0082f8ac94f1ef53e235129e1a9209330f4e8327415920d4905598317414ba165d0f2e8247c1b661e9f066f87b7cec4e4d2717b287c2c11160c1b0f8d85b6c864f0d5f0bff85934a0ca7eb2a693c5ffcfc4e79272c135949e1762643334135e49e100216eb0f7585c2c11160b0b068d9a09c12017e2784f885f543f1271c70bd65d89ee04e522704f885f542f5a171b0b8585bace70e0d5ea913c20042ffe44270b8582c2c12026827068d8222c3dd65826a213c5ffc2dd65827ad008c5bad04f0bb10b4a85f32e04f09890f448bd9416161f0b0b858222c12361f1b0be6826d42f5947c785a49162cfb8e0c3b0f7d8345c1b9269c70bc89f282fb8f1fbb06838321c2d620b99062c85e442f8609c31dc0837a2d38f0da505a298b22e38f) (ReplayFast.packedGroup 6 0x8bcb3dfc352415927bbf85ef820fc1a3e09a5255f87994141e09a5062282614170a75bea6dfd46fc2ffd75bf86a482acc14ba1e5d0627879dc2c7e09af3b5f82ebaa37f0b0b0f4585c2c131616eb06ad87e6cb9b176bf84179bd6c1abe6abf37775eafe3d1e1f4d06c75aafefcf60da4a55fc313cc57e1e76a95fd533cfb1162bf8507826941352773eae5fc200412621e31044882d44120164bf8bad87d6c1916098b0be58232cde7d70bf84ab85d5c18760b3b068b85a1c9f1d6f3f8fc4906bc1091773f86a4826941b4a0ab30bff8317414ba165d0f2e821cc93be163f05059669cdbbe0c5f3337820bc15720d5f291082ccc1a660a130b29978fc12761e3b3f1fd6decf1055e3f86d2822f42ffe0dfb04c38591c3f8e1f9705eb820dcd07e4fd30552830543fe617c50631826bc17c60d1306ad85c2c1036099b25b583632d07f0b4906d2822f42ffe163d3d2f83724184a0c15216485c942de60baf06518354c2fc60d5b05ad85c2c1116099b0bf5836f451260df4b6efc22f43dea1f4d06af87a7cd83e628b35bd8a24c1b7949df860082d241b4a08bd065e9a17c76f25a5f0fa68357c3d3e6c1f155798a2c1b7a16b906be9707c550a3f39066f824ecd4561f5d04c38591c3f8e17e70fcb82b5c17ae0d3d3d2f837248cbe595f0f998255c1aae1757061d858ec16761e47068b82c1c168e16871fdc825f4b3a617190bcc8590419020de9049087f142ee2702f2164831e4f0c9595f865e85acca51a09f32164828f42de60dd30f368283412fa1f2d068b830ec2ccd465fbbe5904aaf4bf612b06d25697e1b4a666f0411820bc1abe0cb304dc892cc12ae17570f97830ec16764a7b068b85a1cb6f64f8eb42fc2d241b4a4f1f0fa68208c1abe0bbf125982ffc105e1f2f06ff82ae494f65b7b065f9e20cdc9661f90bdf824ec3f7e09870b2387a9c2dce0a170fcb82b5c10fe16f5063f82afc14fe167f0f3f825fc1afe0b7f0bbf87dfc11fe6c9f2e95938ac2c7a17dd0fee826fc1b921eff3f9982bfc928e0cff0f3685afad93f0b4906d285acc15260d73055283054184a0dc929bd950c4145a0dbf0b5f827fc19fe16ff057f53c7e18020da5045e832f43d3e666f06af8aabcc51616b9360f836f41afa5c1f066f87d74d4560a93390f824ec150e171705ab9c7e412fa3fb936e585c64116679b3066b85e64108616d30b1d85904c0320a4706408329413a20b38b90fc5eec130e1647050b82b5c883d5c1f854a9d5bad83f099b0fcd85c2c13161e8b34a75107e1b4a16b30fae82a4c8d320d3d216494dec1ae60bf30fb29c2cadfdf0d4904d282acc2ffe0c4f3c378317414ba165d057b8347c17be083f0f59836cc3cee0a0f065c826a4cade093338b793bbcdf9e0d4d05a6824ec18be582f0f4f507be2e2e0b57302957bbe1abe6eef925987cba9ddf09a530b787a7cccde5e933a438fee412760b570659822ccd5f60a13066f913bc130a0b8505d78c9bc2fa61edea277cbdbceade0a952db785bac3dd609eb06f585c2c11160c8b0b4582c2c1a36174b0fe59cc4c835e1fccadb7c32f42cea316f280d87b7c2e160dd3048d825f4e642099304d75d5be3cea42313c93595be134a17ff0b1f8282c188a416f38b7c25843d3e616fb7ad9c8ba82df0da52cd3991bc8cde082f055c9c8bcccdf438f0f4f519be3dea5e932a7d9d21c12760ca7207d87a7cd6f63c9314499b50485d6170b280d859d2c8df17ff2237c79341abd786f86a482694156617ff046283314158a08f70437823bc2dde17b705fb832e413524eaf06f78282c188a176506b582dac2ed6170b064585a2c161617cb0fa58e594e626084920d79bf3c1a9a0b4d049d859bcb05e0a6ea0d7c200412621e3106c08836a9d5f17ff3517829bc169a09613253859bcbd267487049d8249c16ae09a5065e8fee4d5f60cb30459825bc2ca670af04c282e141b5e437b0f575c2be1b4a0cbd17b7964bc125e16b927c39a39cd65e0daf05e98346412fa090327e75acbe10020cbd3ca787bc41be2090106b782c2c1ba6170b04be8352c67f209310f8898beab25f08013b17836bcf29e1ef1048082c2c2e161e6f06a585d443c61762f865e85f4c17a6396f04be835f4bc756a2f86d297face45f422f049d878ecd05d422f8fe38285c6d0a173d05a4836942d664e7b15a285fccc101582f8f1d9321ad05f5b7b34bd520be2f027c2ab817c36942e4a0a85060a886143e8d5fcf906d87e22df9f7487161753f3e713e1798bbe7c20c4b69e0c4f0600832f4bb9e0915068a9cf3ec1661fef06d282ee4182221ceaee7c3694c99e09e50f4f83334f39d65cf8bd8913f28b9f4053066f5e73e18220c01065e9e62412761e3b05438329c2e2e6ccf057a833d48d9e08c106819edea8d9f0c01256787e6419420c80a567c32f4d99e0af5067a87e6412aa094304be5b33ecd320cbca667c3694e99f0b450b1f5533e1ba67efab267dc33c3d3d44cfa029824ec3c7678d2b467d3d3ca19e70cf866699d3aa19f09a506d287e7c188a0bb9259587fda9e9f1e9f06668e054fd15674f86d282ee41822797aada7c32d4107e6e4ea5a7c2334e90d734f841d878ec2e760c3b049d87cec12ae0ad70f8b8fee419667f1304595e53e3f1257bb05025a53e10020dcb0b75821243cea738710725f93edd9608cd252b5b93e17be424ea727c369417724a4eab27c26942f4a1f8504c285f645fee0918a527c2a242f3a1fe13a27909aa849f6b8f1a7c5f13e18020cbd0574833a4a90d744f860082d24a30a61d32e5c940b43c920dc9060482ca419020d912d955fe3e3c765f8f854385c5c9f1f0c5937d582962af1f0b490f1d8b37c127609c922805ae3e1b4a1fa931c782334871d638fa6c790e3e2ffe0b37062f82534db754d8f84d287bd4ac6e16850b3285bdc2ede17df061f83694a91e1fe506858382c12160d1f060082d242d66085d06b982b5c12761e3b31478344416226146b147dd23c3fc2674104d2827dc188a174eba47dd45ce62d548f842e83004169209a506d29503c1512)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4a1865e85acc3fc60c130bcf9cbec3e9afd20c250c313c1b4a0d450f4f87d34899de8a1865e85acc16461f2305cf87d34d48dd0a18bef8213c123e0c3f068f8313d23820da5147c85d141b4a6a2b2c4093d6dae41f721a0fd8aa136e43097130e875c861692502d20e592f2ccf761e493a1e8372376433877069e76c8616920da50b59831cc11ba557b0fee837241c4a5516c990c2474dc9de32186fd8285c15ae4386c190d2bc485c5fd21b9238799b7a430c0105a4820ec3df67252d690c8204eaf5cd218507824742c7df5218f2c9df4b6a4317ff053193cb4a0c9e52186de83754112a0c74c290c2d241bf609870b2387f1c2dce0a170fcba48841b91f121f110820fc15661fb36090784861936cdc10b4d70486134a0da50bff82bdc2c7e0d0b57008317c1abe0a4d431085ce43e720cb90f97820bcf6d61e76c310f288554421e776d10c33341b4a0b4533a76a887ab82ebc0e510c3694141e174504178ccbcc6559221a57683693c44309a50bff824cdd8421739065ca5084199a1e76f610e7f05a841ac2186d291a1d48420d4533a78b0bba8436f5b4a10e908415126986d210c2d251042093b06fd8285c15ae2081202985cf4e7f66712c410c3004197a1e3b065385c5cd99e7e87067a82bd4ce2616550f2a9edeb3f830c4d066687d35c7826f5b041f82acc3f660d5f062fb57041b4a0af70f3bbaf04141e0d4520e57af06134a09a91cb2bb90317835933052c7cf06150e171728c09b33cb265e3c186d282f943fca2081056b85b5c12760b3b0b8bb1d035b830b251224737062e160c8b04cd85d6c8cfdd5c1858587a2c2e16098b06ad87e6c8cfdf9c186d282f94dba5d9c186d282f94410208d7056b87b5c1876093b0f9d9c26b23830da50bff87afd6a82080b05f287f9441020d0b07058242c11ae0ad70b6b87b5c1876093b059d87cec3ef61e3b0b8b85fed99820c4d2237bcb0355830dcb046d85b6c64edf2c1fea0b3505058267412dbd8a3bb45830d5f05268317b05837e07147785ffcb69e7317064f82934113dccc1855985ecc15ee0c4f068f82f7c2c7ef8c10f3b96d3cc99df8c184d285ffc1972a7410f4f999bc3deae0c175a08283c12c24dbf7fa0783062d424dbf7fa096204141dff4184d285ffc188a09a935bda8d05a502289305f185f8c2e1642eb04cd978c34e835b7b63a0c32f4a3026ccf041787da411d24e2cf5a0c269412924d1523b498eac91f61eb1227e83614175da34184d28311472ca64befea0c3004197a0915068a821dcb69e73cee6a0c26dcb69e6d8723836d506ef9e95010544820fdde020d1f0627a6503f283081f050887d34810d99418559bca043f6609a50bff9defc1b4ada410f4f87d341a8a0a1127adae903fc83099b198f85c2c16a27180f720e59042e160d4b06ad878c48cfe0b51198f659061616099b2e5f8af4c8cfd8641861587eac7bfdba41b1959072bb4830cb50f3b820041a920da5045e82acd608216a106d08318415ee09010f8587a2c1116098b060d87e6cbba20a5d0f2e836ccccde0d5f28328d8e41b7a1f2f06be85ae4839661d332f98ffe4127609870b2387e5d4d01b041b25382bdc10020d4906d282acc2ffe0a5d0b2e879743d660db3062f835141abe628b5ac0936fcf1161f2f0b5cb66042c7e938104cd85c2c2dd6165b06ad879d4e70e47cb0bf19d9c412019381845e85ffc1b7a57bf04f5837ac1916168b0bad85f6c2fc61f7d04179056c1665b58184d2836942ffe0a0b05b2858fc49661f2f0b5cb6606cbe6093b06fd8261c2c8e0a170fcb82b5d4d025881041d85cecd4560c3b0f9d8337c12ae1f171fdc832cc1166165336f987b7c3daa316f1ee182eb34d030b492816972e41b92628704a49e97c1c121eb1069e87d74ed99f281f64082f7d4501d28186a585badb901e281b70383693450358810508953ecccddfc8184af953ecb101dc818f3abd4042ce9ec8186d28351589020bdf06d2a52049eb641caca40dee4dd102666ed240c26e4185dc48185a4820ec667e2f1b061d87ca48a29e881af499d21c12760cfb0b8382a1c16ae09497980923ec3df617fb061d87cec102e1ed735907bc06189a6fcf049d878ec194e17170bffaec0410ee09b718778a0bc81f60a76dd80c5ffc3c9a0b4d06d283514143e0b8f76807cc0618020da5065e978cc13723fb93103822cc177a1e43042c85d041bd1ed01e6809a64c193dcd01864f99c1c585df5018400824c4905e1e30ca80c2acceffe16850bd9826942ffe77bf7480a6406c8de1e76f480c2694117a0ab30bffa78041c4609230f7b82ddc1c1e09e32d3f826a41ab627e5325f6780615ee8e010f3b6b806c7f61f4d4b0063806141e09a504d4b98041abd9601af499224bcc0309a50bffbe00574020a0b26676e8061a920da5045e82acc14ba1e5d06278347ceea2163f42008317ca4420d330599859143c8a0baf04d78354c1a260dbd04cd87e6c663e170b04c587bc41b961e8b398961006dbbe466efc00c5a8472ca0961058587a2c2e16098b06ad87e6d00020c4f068f87a7c18bec0018fa691a1b000309a506d285ffc8cfe0a0b3a675dffedfde0c4d2fdf85a8415ee5a7f25ff5affe87fe0da4a5ffc26942ffe77bf041f917fa87ff16b938fc987e4e17e093b24a38261c15ae4c7ea2ffc283c1a9209a506d2822f4156617ff062e829742cba1e5d06278347c3cee1e611cb2825843f421ea1058587c2c3d161e9f0b858222c13161f4d06af87dac17d6091b06ad838ac14d60aeb060d87e6c18be36390f97820bc2d727883049d8261c3f8e0ad7233f8282c10ca09650b1f8208ca30a70bf24a3832cc2ca64c7f050982ebcfcfe1f8d06c68278c186216a305fa836f42f2a1e830fe685a241c097e7f8bff8298c11c60e190ffa9e084186273b0a33fc22f4a84217fead3fc2694117a0ab30bff8388c12460b770707832e48ace3964a63fc36941a3217252d108274c17a61e593999960ca90ff0c870f9382c9c18b208f5058c822d2bf7f09a50bff99efcef7f0cb90f3b55efef1ce) (ReplayFast.packedGroup 6 0xb9b0fcd82d141772170b04458322c13160c4b06a58372c3f560beb048d8236c3c960e2b0b558306c3e3616db065587a2dcba26cb30f7687a74d04e0cdef2e8c5ffc119a0d5f062f832541bea082f0b2c87d8c9ee61f8d2b2782343e3a30da535c787bb43fda0a1d0f6f8337c168ad2d104cd85c2c17d60c0106d29cdaccf766a2b399582ee4d1660c81049d8233415ae0bd7062f832541bea0bf5065187c44f3f65b2b0568a9583a5a30da5045e85ffce6d667bb35159ccac177268b330fc824ec1abe08cd063d8241c130e16470fcb82b5c18be0c95506885c2c1036df51283285fac1b7a088b0b5182d6c13c61e630f979092c105da0d1845e85bac17d60c7510d897b2bbea30da5045e9cdac1772df11345963d46134a0da50bff820c419720b4d04d4825856ca21eed0ff6828759a421edf066f8342c18020b4906d285acc168a67bb35158fde4e656093b060385f9c142e0997056b82f5dc642b9610fae9df2c1a7a2aaf0bee87f74f3f616b906b98372413462025068683894b2be1f3304948255c1aae17570bb882dc41876163b059d832041a2e0b070b4382c647f720de90bcc6d946180209a506d2b3a442c7e0d0b6bc885a1412ca098505c282ebc135ef05105a18babc13361f9b0b858262c1a960ccb06e58246c3d161e3164288337c3d3a6a2b06c9832cc2eae0b3b0b43b614415020c81041787c641372da90ec28c20041202087105e082e2390a3080134139eacbe0a308bd21c7afa4537220cdf1937abe443dbe0dbd064e85c0d2382309b31696be46117a0a9510e9879d43efa6a9aebc8c36942ffe0b4579c8bb64419865c1f21c78337d3723e6910f4e99eec3d7e3f793ddf7ce4610026527066f87a74cf763f7948e08babc1336170b06a58372cdfd5ed918400a16445d5e099b0fcd85c2c13160d4b06e587a2cbf9e1e30c2c8c2004c94ec1910b8582c2ca03609010b3a827ac1bd60c8b0b4585d2c3f962f7d0f187064618960d4b0b48824c37d23099b0fcd85c2c13161e8b694073a46134a17ff050582b0c9b7e64a77fa079a463d3a67bb4d488fde412765e93292376a462ed21798cd48d361ce90dea919fdc9c2fb55230c3b059d8345c2d0e8c90d948c20ec2e760c3b0f9d8321c3e2e8c90c148deb1519220c870b43830ec1676083b057d9232319230cbd239297b0414b1d49186d285ae49f0de491e2489eb147f71c491a68a9eb1497a6748adc48c2cdc2ede17df5970b67054121c89186a482acc18ba1e5d0fa48317c19220bf4d048c3695dbc2bb110ba2959edde21df1186af886c49915ef1186d29a8accf766a7b049d87f1c2dce0ad76f7090b8dd2c2772b05dcbfb8376230da50bffbcc44167e0ac306a2a92048395f311c308836941a8a567b06d2b1845238241cb057285ae42c7e17ed0f6f93454f58a8321257887dec11f60cfb061d858ec12760abb06dd87bec100e0e270f338315c1bae1fa72029ae58418020b49065e85acc3eba0d3d0fee85f741b9217d106b9859c4b62a3a2f2e69825b42cda0c8104be832641541c6119f7f85ffb0c230c0105a483694117a17ff06a282ee52bc24d6b2b3d95cc416860ac3066187d0c119a0def0f9f87d7cb2d60dbd06cd82e6c11160c8b0b55832ad0fc280110f24825242ce209715e90830ec190e0c59052c87c8419021e3b049d837ec1b92756d0594938f42eb208b0c008c26942ffe1f7b057d830ec1676083b068b85a1c9f1e0c5945e082abc17d217af0f31ab7030fc34d153d62a0c84f7c608fb067d82bec19ba167133269fc042c76093b059d87a44172242c905838389c1bae16873e327b7862ffe164f04a7b47858bc20b4f0561a57861b4a0d4505dc9072b8bc30da50ba29ab4cacf608cd351599eec17726a7b30fc92f2c1276766ae8f0c36951dc21f8f74b0a4d842e8afee1b3ddbe584d4f5dee18fbd85bec18761f3b068bbab831dc317ff737082b0c169e5f51437079b861b4aaae10ba2a1b869a2a7ac5419085bec3e76eae18fab9b72b55c30da505a7835144ade638ad970e6d85c5c29161104078b861b4a0d457a70ab38305c36a8b6fb0828ec3c7650c10beeb1d8359c358810ff0be5843c75f4e18fae9620410761e3b061d824ec102e0d3d0fee85f74169216b306fd8301c15ae7d7b06e4835cc2ce2db2107069620410760c3b0fbd8599cbea5df618b599aa2c10761e3b2860830ec12761f310ffd837ec15aedb2106b971d862c76093b0b988381c700aa560cdb0c36953ac2164f04a787e3d26c20d0b0ba2905eb26c30da50bff82d3c158617ed32538263d2ac2e960ceb0c36941a8a0da56ab0a35862ffe163f147ca6583aac30d0b20bd655861c16090b64b06958616920dfb050baec83f2c3093b5cb0c5ffc2ec6722accb0c2b0d2381e9618f7a87d75c2c1c961f8b085dbdb381f1618bb785acc1ae69161a16982b5bc2c30b49065e85acc2ffebaa105a1b49842cfa1e7d0f3985adc14e6f4a10561822fcbea27ed104ab82d5c3eae0c3b049d87cec10760de7050b85becb1020d3d28e987923a4c317370bef8347d58c2dc615e3092c1c133dbc61d55087a7bb8c31e8f3d5f828448ff5ac618bff82b0cbea20c4f68d0aee85c0c209370647831bc15de09ef17578266c1b361f9b0b858222c1316091b060d87c6c3d16f5a0f030c58fccf76417b353d824ec142e0ad7069e9d7ec12ae0d570fab830ec2c761f3b04338799c2df61ecd5b90bc684c50dbba18f9e8205c182e0a17061d858ec1276083b0f7d8219c1a2e08d705838799c19f60a8705ab87b351b4263ab7e409d72dee418da1d35082fbbeb4308cd0bb7879dc1a920da505598317414ba165d0f2e82bdc2c7e0d5f1b1c9782c2d721f2ef8d0c25242ce2bd20e8d0c2d242d660d5d05ae878fc1a7a0817060b8285c1876163b049d820ec1a2e0b070f33833ec150e0b575350d6205ee42094906c9bcc0375430b37042e85cdc2ede82a0d550c7d343e7a0817050b830ec1276083b068b8329cd32670fac150c3004197ad0a17450bd28509420915068abe5043fdd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf049125987cbc2d72a448eea4c2695e51252bf1fbcba924141e098505d796dec1abe6bff472487cbc72ca2a391b1c6e526134a0da50b59aa925e51252bf1fbcba924141e09a960c4ab8041abe8e491cb287c2c11160c1b1b1c820bc3e5e0ab97324639262d6624b30f97820bc665ee649bc419c2fd7112093b0459832cc15260ad7373d7a926d326c490d524c26943dbeb24904d4a1e236493878971248357b2493093b26c3789261b4af049125987cbc2d72a4492dbd9f624d456734f0b298337c175e0bed06f887e24e38e1facd224f5244c3a65185049d8fde4e17e0ad76000820bcba56fa0936e57c126117a16a11cb282c2c3e161e8b0b858222c13160beb060d87e6d4fe2363906de87cbc16fa177d6a48837d412760c5f0fa6a6a430f130da5050785ea414224f5b27037ae261b4aa8f17278ace25f9e291c0d9c4c26941b4a9e890b428799412caa5890b1f831141b0a1785050782ebc135e17a905088c704deb6093b056bab4834b130da504998342d33121e770fd49a33b3313818958c487b7c1abeee410b50b442363131fff04d68357d5442e1210b8e7062610468a88c0c4c317c3e9a9a91049d960bb3d1309a506d285ffd5de2080b05058299416ca163f43f88cf4c3e9a0d5f0f3b8317d121209ad5e4482dd4168a8a89a95f96debe5131efb06fd85fec1876093b0f9d8255c2e2e1ed73a456f2261b4a1fff4784892cc3e5e082f055cae224139a0d1d064d85a6c2e160c8b058585d2cb97db88985a4836942d66082305a29b92d652270bf3c418fde4928e093b429087b4c15ae09c93469835cce9160d6d2f9c95ccc1a2d8f0986d285acc3ffed909041182d14deb652bf30fc9c7e4c3a6093b1fbc85b9c142e0ad772488283c1b1239650fd082c2c3e16170b04458246c19360c1b068e8d8e4105e09cd0f97938ace17e17dd0659835cc142616930416826bc132a8640ec84c7ffc3cc2365f0b8e8cfbc161589098f6fa3fc52812d10986d28208c168a6f5b28c29c7e4c3a6093b1fbc82b5c9c0e0a0f05f68e59419be1f0b7d049b72c1116ea91060d8d8e43e5dfa098600836941a2e0b170b8b830ec2c76093b0f938205c12ae0e07059382b5c928e0cb33afda9584aaf60d3d0b5285b4c1a5a08f5045a822842e4216a8ca04c369449661f2f041782ae410460b4537259e20d65223f79049d9c2fcba560a17056b9251c19666dcb3afd8345c162e557b069e830ec2c7616d30696921fb1fe30da52dbd82844168a6a2b4a788283b4fe317ff0531911f30fe30da561f8837942f523f7926c38283c2ff6093b0f9d85c5cb31241ef0f6b9b7cd69e1c3f1f1408283dbbe25b7b46f8777c63c7650c1049d87b7c80a694f0c6f8e17c43dbe0bed066f9014c12760ca70b8b9894b0be391f171907e7c61b4a1fa971408283d03e20cdf05f687b7ca182e32124bda47c612760ca70b8b9224cfd0d81f1a029824ec3c760ca70b8b925ecc4a5aef186d2aabc43cee1fa90666bc48492f608110f1d94304141e093b0f6f82b5c17da248122e76abc705e2f1212dbd82844141ee2f10fa6a8bc3c5e354fb5178c357d54420c5ec178c3695f9e30de50bf28fde41bf60bfb049d82cec3c76171753a06d3c6f3e61edf4a78c2fb419bde4f184d2836942ffe0cb906b2879dc18221fa97890a470351e309a506d285ffc3dda582105ce836742d3a089d0507858fc3dbe0c450505b89c5dce21e770fd48333556e217390f9c87cbc105e0c112bc797a0418f6093b3f1f87914cb9e09aed5b8c20041b4a897104cd8366c2e16088b048d8276c3e362e7f059982ebc162609af0522a55c59ae3b571048082604d565b5718400837044525957186d29669c3d724e8b0b9289204182260a10fe29140412761e3b79e0625c6117a17ff384982f6c1916175b05f185f8dbce20dbd047e8af0bbce308bd06418fe5bdce309a5045e85ffc197209a91cb2a8d042fc6ca710599834cce1261f7d04a98266c1b36170b0445aab0394e30bdb0fed8322c1316174b04159bcfbc4e30b0b0f4585c2c131609db0fcd9c24bb8e309a506d285ffc196a81b1050785ea527621e77065c82d35c0e21eed0bce82a74133a3aff0b1f87b7c19be0a0b05618e3fc2d0a16b920ad820bbc0e30da55c48bcec42e8a0d0b63d882d0c5d5e099b06cd87e6c2e16088b04c58246c3e361e8b27ad9782b8f6391c13062b9244b1021e3b1017820ec2e760c3b0f9d9bf2be76317ff0b1f9649532c193b186d2820c5db62f5b10685882051ac20ad730c5be703db6317ff0f7685e747dfe5b4efad8c5ffdf362163f46b082b0cd71e59254170a5783f3630da50ba28e0549c9e0b4317578266c1b361f9b0b858222c1316091b0f8d87a2cbc1581b186d285ffc15128f510f3b87ea51962163f068596804134a0da50bffad2c42e721f390f97820bc168a7e4f0bb09cdacce827dbb066f824ec143a0ad72da782d0c5d5e099b06cd85c2c1116091b060d87c6c2db643272ff9632c62ffe0ac349906d2c61b4a09330685a7f45de6216a117b282c2c3e161e8b05a282ee42e16088b04c58312c17d60c1b0f8d85b6c3f36432717579a2ccd71e08cd0fdab2243de630da571189ae3c3dda1fed050e87b7c19be0b45040083694117a0bb9399599eecd456736b049d8357cacd661f9063d8241c130e16470fcb82b5c969e0c5f6f18b94c417d617eb0b858222c1616081b0f7582404a0cae520f298c2004134a08bd0bffb7d4443620c1b050d836f41116098b0531ad4843e1608ab04d5821941202082f0b2c9092c5fee1f2eef18c20041802099b06cd87e6c2e16088b04c58312c17d60c1b0f45b2244120216b5056082e341b1a74b30640825443ea20c630f489574dea421f2ef118c2004134a0da50bff82d0c5d5e099b06cd87e6c168a0bb90b858222c13160c4b06658372c17d6091b060d87c6c2db61e8b048090c9cd96608cd06af8317c1baa627320d982e341b1a0bc105719754cd1160b85043867f4610020da50bff8280415020a6178e882d0c19861f4317578266c1b36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f3b0fdd837ec2e766100d3d4c26942ffe1f2f0f9c9669b775392a94e5476ea61b4a17ff75d4e470557531fa9695472ea61b4a0d0b06ce9224d238292490b8b78ea61b4a17ff6d5485a141bca0be578d4ba6a51b52163f06cead2a31b5399a92c10822743dbe0da50b2287914175e09af05a9837c49f0a87c8ccd4ed2a42ffde9a98f76b77c51be2a4210b1f7c6a62ffe16a150d487bb5bbe29aa8d0d4c26942ffe86a92c1083674113a163f0f6f8282ded520c110f3b7daa6134a0da504d4a8aa4ff82315f0b2282ebb0d530c112dbdaeaa6482a6fceed54fcaa599519aa9a4bdb4aa3d553990106d287ea4a182497af954c5ffc1822d2a9a237879db25531fdb123ba1ca34553099b0fcd85c2c13160dcb0f45a1ca33953e2714394899b4e125cca98bffb22a5a952b4a9b243a8b03a9530da50bff820543f524d870f3b824ec1a9a1e3b065385c5cdef60c5ee454c26942ffe1eed2c1083674113a163f0f6f8282c188add2906d2aeca4ff82e271384987f6c1316082b4394879dc3f520bb97714aa4a414b187298400a4ca41349bb2984008269413361f9b0b858262c1b961e8b6194879dd265309a9398991acc1091c32986d287ea41772ee296094774a7ca52099b06cd87e6c2e16088b04c58246c3e361e8b7de4794a6ff82e27138498276c1bb6170b044585c6c1a36fbc8d494f04a4ff82709306ed8222c1a3687c904d785da4105dc12984cd85c2c1b96091b7be4a1f24135dee298bff8321c150e0c3b049d8357c18f60a4d0b5882ac4d8ce0c5ec314c26941b4aeb8905a1aef243dda582105ce83674113a0a0f0b1f87b7c188a7fc104cd8366c3f36170b04458262c1a960dcb048d8306c3e361e8b7de4a1f24135e1e455c14879dc1822a828dc14c26942ffe0cb904d49bcfb50530da50bff87ea4199a0bb97be48321c150e0c3b049d8357c10761efb063d82ac4c20209510f978798c3f19f7c9862c8296417d24ab305d7822643e327c4ec3e4c2c4ce641fbc9e6b88200377930da577a4858fcff82099b06cd87e6c2e16088b04c58352c1b960c1b0f8d87a2d2b920be50ff288205c5920ad70f3b824ec3c765b7b2fc79f82b2b9309a50bffb0b25c5921e77065cac724b6f60a110f1d8283c12760c45104daa32363930da5776487aa42fca17a91fbc8283c1bf63965049d9fe3cbdddeec986d298fec105e09b906af8d8e43e5e78835948824ec1bf61fc70b738285da5920a0f796482524ee5682912e957cb263ef6aa91057d74b26134a0c45546478b261b4a1fa9386770b261b4a168504f2837942c8a0d4505d78283d51921e77066683044f312a421049d878ec194e17173f43833d43dbe16d506f88b2fb519309a50bff832e413523965379f820743dbebf492dbd943043e9adf48dfa4d8fedbe930c5f7f208357bde9309a506d285ffc1a1697490f3b832e54e91974986d287ea5b441a74986d282d14134ab9490f32a06243deadd490f6fa4d250f125b7b04c29cd3c175d934986afa1e241b4a) (ReplayFast.packedGroup 3 0x213c15ee0d4906d282acc3ffe085d062e829742cba1e5d043982cdc2e6e16f7062785dbc123e0d1f06ef82f7c2fbe083f061f87d2419921eb306d9b71c43d3e86290626b29a4141e17a905ceba9a42c7eda696b34ab0852381d66986d285ffc16866487062f835141a9a674f0f3b769a6d32608115d547a9a61b4a0d0b7140729a61b4a0a8971d482d0d88d21eed7278ab1a42c7e0d0b2449be7c42e2e093b26c39bf3b58d309a506d285ffc12660a0b040e87b7dd552aba97610711a6134a0da50bffb2ea42c7e0a0b0622a21a42eeaeba8c434c3695b7525821044e87b7dba52e2715dd4879dc3f52a7a90f5c9b33c1a2e17170f8b830ec1276))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 45 ||| neg 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 45 ||| neg 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩, ⟨(sz.scCapC 17 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 45 ||| neg 84 ||| pos 103)) (b22 : f 22 = false) (b45 : f 45 = true) (b84 : f 84 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 91, 169, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 45 ||| neg 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 91 ||| 2 ^ 169 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h91, h169, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b45 b84 b103
