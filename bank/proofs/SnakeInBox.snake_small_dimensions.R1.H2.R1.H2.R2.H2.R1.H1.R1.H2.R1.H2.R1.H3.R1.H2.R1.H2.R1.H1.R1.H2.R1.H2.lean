import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed32Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,true),(38,true,false),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,false),(38,true,false),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 24740957888517) (.fork (leaf 81000834017453136196747268) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719893919480815894662) (leaf 1187857))) (.fork (leaf 44531361898505) (.fork (leaf 44533509398543) (leaf 44531361882121)))) (.fork (.fork (leaf 44533509398541) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 118208171548823) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 2080595979) (leaf 1812094987))) (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (leaf 35737416605737)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (leaf 106115288719529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67623924949019))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472877) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 8657575993))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575609)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 1630279)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 99135164195684672269221896))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502109321) (leaf 137826103698209809360273604))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886871749) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1712209) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (.fork (leaf 51132995510293) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 53332287348809) (leaf 53332287348761)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903761928345) (leaf 142662397308512430458568856))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538517150) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051153) (.fork (leaf 70925010280529) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (leaf 6778806307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 16309346531) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738601) (leaf 57731139051561))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 1941613) (leaf 110016824881924623630630988)) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507191877809) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (.fork (leaf 16846250203) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 70927023611969))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358904001) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (.fork (leaf 4243733) (leaf 4276501)) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4292909))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (leaf 4292925))))) (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))) (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4407743)) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767))) (.fork (.fork (leaf 4456919) (leaf 4424153)) (.fork (leaf 4473305) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))) (.fork (.fork (leaf 1204235) (leaf 286731)) (.fork (leaf 1138723) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (leaf 1138755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 11274616867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 876579))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 100067101294636) (leaf 12550766636)) (.fork (leaf 13087637548) (leaf 112161729380396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (.fork (leaf 12550783022) (leaf 13087653934)) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12550848566) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 13422362683) (leaf 13423304776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (.fork (leaf 876603) (leaf 1532011)) (.fork (leaf 942139) (leaf 1532019))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692))) (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 14698479688) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (leaf 136353133035596)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (.fork (leaf 136353804124246) (leaf 876635)) (.fork (leaf 1794155) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (.fork (leaf 113) (leaf 96)) (.fork (leaf 1275125763) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 9866141827) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 7147429601283) (leaf 8246941245443)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 84122371432583) (leaf 92919001325703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 86321394720901)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112710479093893))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 87420906365063) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 44531361898509) (leaf 44533509398537))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 47830836371463) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122713866717090412655427718) (leaf 88520954929301))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307280507017) (leaf 119307817394313))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 6107127827) (leaf 6107127819))) (.fork (.fork (leaf 6107389979) (leaf 10671579283)) (.fork (leaf 10403078283) (leaf 33537051025421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 122606218076311) (leaf 1318945))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 100617059377319) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291364786691915910) (leaf 128104984289417))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128759233702948603344208010) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 35737416622125) (leaf 106114751783081))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 103915996995749) (leaf 1499191)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418967))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 66524816023605) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 106115557073053) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 4362575921) (leaf 4362543137))) (.fork (.fork (leaf 12953575613) (leaf 12953559201)) (.fork (leaf 17248559293) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 47833655336967)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 137221566956385805480247430) (leaf 57729259970569))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 130306155323533) (.fork (leaf 139035177109789777520525452) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 64327403610133))) (.fork (.fork (leaf 64327672045637) (leaf 121510330785941)) (.fork (leaf 117112149942421) (leaf 134704470319253)))))) (.fork (.fork (.fork (.fork (leaf 134705007206597) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 65427317907527)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 53332287348821) (leaf 66526963769431))) (.fork (.fork (leaf 66526963769417) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 136903762026649)))) (.fork (.fork (leaf 142662397308512430458568904) (.fork (leaf 139103053717661) (leaf 144474900589715786290544798))) (.fork (.fork (leaf 70925010329693) (leaf 6913040483)) (.fork (leaf 6913024067) (leaf 15369789635))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 66527500509225))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 68726792429613) (leaf 132507192107217))) (.fork (leaf 132507192107185) (.fork (leaf 141303419363561) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 151125025727869210456785076) (leaf 66528440279095))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638)) (.fork (leaf 66528440393833) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 8389615731) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 17114816747) (leaf 16846315707))) (.fork (.fork (leaf 16846250171) (leaf 2072701)) (.fork (leaf 68727732019293) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4358441) (.fork (leaf 4325683) (leaf 4276535)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4276549) (leaf 4260169))) (.fork (.fork (leaf 4342089) (leaf 4276565)) (.fork (leaf 4276567) (leaf 4342113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4292991) (leaf 4505987))) (.fork (leaf 4440453) (.fork (leaf 4456841) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4456855) (leaf 4456857)) (.fork (leaf 4522393) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4489629) (leaf 4538781))) (.fork (leaf 4506021) (.fork (leaf 4555177) (leaf 4489643)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424121) (leaf 4473273))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4456895) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4473299) (.fork (leaf 4522453) (leaf 4538839)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4555249) (leaf 4424189))) (.fork (.fork (leaf 4489725) (leaf 4555261)) (.fork (leaf 4456959) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335307))) (.fork (.fork (leaf 12214255627) (leaf 1597451)) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 745483))) (.fork (.fork (leaf 1925131) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 1990667)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187)))) (.fork (.fork (leaf 1597459) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 745491) (leaf 1925139))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 1335387)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 13087604776) (leaf 15771959336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 11543273516))) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 131952938975276)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 12080144436) (leaf 12080341044))) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 131953610063926) (leaf 1597499))) (.fork (.fork (leaf 1597627) (leaf 14362001467)) (.fork (leaf 1925179) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715))) (.fork (leaf 1990843) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1925187) (leaf 1925315))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 14227824724) (leaf 131955623329876))) (.fork (.fork (leaf 14362042454) (leaf 131955757547606)) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 16309420144) (leaf 136355548954736))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨⟨extraU0, extraU1⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2d180d1a1a8d05460146872360c8c048d0c468223002370f86078685c340e18361b05860186874341a180a1bc3218121a010d0f060706c2c180c1a1a0d05060106e1c0c0c0d0206860302036000c1ff507fa85fd01fd7c37e817ea03f50efa06fac2be80bea19f504fa00fae1ef40ef50b7a81bd06bd60af402f50e7a833d013d7863d023d401ea1f740f7585dd01dd436ea0b740375c3ae81aea05750cba04bac02e83cea0e750b3a033afc34e814ea02750e3a063a811d618740875003a87ed03ed70bda03da86ed41768076b0eda06da816d43368136bc03683d6a0eb50b5a035ac3568156a02b50e5a065ae04b418b5045a802d07cd60f341735039a86cd02cd7c06683a6a0d35029a0c9ac1268026a1e35071a0b1ae06341a35051a808d070d60c3404350c1a820d000d787f503f542faa07d41bd582f500f543baa0dd405d5c33a813aa01d50f6a076ac2da80daa1ad5056a016afe1cd40cd5026a86350235401ab0faa07aa85d540ea836ab82d500d543aaa0d54055586550255402aa1e540e55e165406550d2a8295009561c540c55022a861502157002a0fca83e542f280f2b0dca05ca80e543b281b2be0594199504ca806507a560e941695034a86a502a57014a0e4a832540928312b044a004a87c541e282e2bc0e28362a0b15018a0e8ac1a280a2a1915048a008ae1e140e150b0a8185068560a1402150e0a830501057e18140815000a87f903f9617e407e50df282f900f970ef206f2857940bc833cb04f200f287b941dc82dcbc0dc835ca0ae501720e72c19c809ca18e504720072e1f640f650bb281d906d960b6403650eb2835901597c32c812ca01650f320732c2cc80cca1a6505320132e1c640c65023286190219600641fa507d285e901e9786e902e94074a1da40da5816906694134a01a41ea5c1d482d4a06a50d520552c0548394a0ca502520c52ff0452005287c941e482e4a072586c902c94064a1d240d25c0a48324a092500920f12c1c482c4a06250d120512f01120e12830940848304b0412001287f141f882f8b81f106f14178a03c41dc5837101714338a09c401c5f0f62076285b140d88358b05620162873141988098b863102314018a1f440f4585d101d14368a0b440345e1d440d4502a286510251601441e4507228591019170d220522809143888188b02220c228211400883f0bf07c20bc281e143708170a03858761036140b0a19840985c03083d0a0e850b420342c3508150a02850e420642f02420c428221401083e0b07820b8281c143608160b80c1074141a0a050419058241004143c0a0e041605f03020d02828140408380b06020202860141008000b87fe03fe42ff207f81bf982fe00fe43bf20df815f9e05f819f904fc807e07be60ef816f9037c86be02be7017c0e7c833e409f031f3047c007c87de41ef02ef3f81de06de416f203781d7906bcc0af032f2097900bc0f3ce0e781679033c869e029e602781c79063c811e061e7821e001e43f720fb817b981ee06ee4177203b81db9c1b700b7219b904dc00dcc3d701d7216b9035c0d5cf82ae00ae439720cb804b9862e022e401721f380f39c2e700e721b39059c019cc3a701a7205390c9c049cf009c0f1c838e42c700c730d1c051c808e438701873810e060e4107200381fd983f605f640fb21bd80bd9f80f6077641bb205d819d98276007643db20ed816d9c0db035b20ad9016c0e6cc19b009b218d9046c006cf0fac07ac85d640eb036b305ac01ac875641ab00ab386560256402b21e580e5985960196434b20a580259f0e2c062c8116430b010b3002c0fcc83e642f300f3386e602e6407321d980d99816606664133201981e99e0e981699034c86a602a6602981c99064c812606267044c004c87c641e302e33038c0d8c82c6406303a33fe0d1805190c8c8246004643c33070c0b0c81864343014338086070641832041818198206000643fd20fe817e9e07e81be905f480fa077a60de815e902f4867a027a700f40f7483ba42dd00dd30d74057480ba439d019d3e04e818e90474803a07da60f68176903b486da02da701b40eb4835a40ad032d304b400b4879a41cd02cd3c0cd034d20a6901340e34c18d008d2186904340034e1fa80fa90bd481ea06ea60ba803a90ed4836a016a7e19a809a900d487aa03aa42d5303540d5482aa405503953832a012a4315208a800a987ca03ca42e5207281b29e0b2803290e94834a014a6192809290094878a038a70b140314868a4145004530e140614810a430501053e00281fc907e485f201f261bc80bc901e487720372702e40ce48272403903d9307640b6481b2435901593c059039920cc902640c64c119001921f4907a40ba4e07481b4905a480d2075260d4805490ca4825200527f0f240724859240c9034920a49809207124189204481849c109000921f8907c40bc4c0f1037120b8901c40ec4f06c402c486624131003130f44074485a240d10351382a200a2439120c88048986220222401121f080f09f0b84038486c24161006130e84068481424321012138042078241c121608060986820282404121c080c09e040818090404800207fc60ff017f103f886fc02fc701f80ef8837c42be00be30cf804f8807c43de01de3f0b78037886bc415e005e30e780678813c431e011e3803c07dc41ee21770077186dc02dc406e21d700d71e0570197104b8805c079c60e7016710338869c029c701380e38831c408e030e30438003887ec41f602f63e07b01bb105d880ec076c60db005b10cd8826c006c70f58075885ac40d60356305580158872c419600963c3160116200b10f980798c2e600e621b3105980198e1d300d310298864c024c601301e310718858c018c7f868c028c404621c300c310218c3060106200310fe807e8e17d007d10de882f400f461dd00dd102e8867402747807407b441da216d006d186b402b4405a21cd00cd1c09a031a208d100680fa8c1ea02ea207510da805a8f80d4075441aa2055019518254005443ca20e501651c0ca034a20a5101280e28c18a008a2185104280028f0fc807c885e440f20372305c801c8876441b200b2386640264403221e900e9185a401a4435220a900291f872403244092218900891802407c441e2217100711c3620162203110e880688c0a203222091100880f08f07080b08818443420142301080e0883044082030238204000443fc20fe017e181f806f8417c203e01de1f06f00af08178433c013c300f00f7083b842dc00dc386b802b8405c21ce00ce181380638411c200e01f61e0f60176103b086d802d8603601d6106b081580658704b000b0879841cc02cc303300d308298404c038c3f83180118430c2086000610fd0c1f402f4207a10dd005d0e03a01da106d081680668609a001a10f5083a805a8781a806a84154202a01ca1832801284314208a000a1c3e401e42172103900d90c164006421d2106900290f86480248402421e200e2185880188434420a200221c3840184204210c100410c00403f820fc10be003e0f0de005e080f043b801b8302e00ce08270403803d8383b005b040d821ac00ac180b007304198204c018c1f8230003043e820f40174181d006d04168203401d41c1a800a82194104a000a0c3c801c82164103200d20f0520012087104188008830c200420801043f001f0385e001e0437020b8003818760036040b0219800981f00c00f4083a042d000d030d40054080a0439001903812006204110200801f0183c005c040e021b000b01e03001d010680814006406090001010f0083800580703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c50b0a4c0a62e4e2029842d833ea7f9321c910a44bf263f7a0b9c9be4c7ee43d2927c98644858543e26086506328c2427b930da306194b72610ca1e949ae4c7a5418ca166c9ce4c7fa4173929c986538c484754121c993a48cb2451922ac90fff830b413bd2ac984068b32265931fff0b16830b410fd2cc9848e82dd41aea0a3517784a326140e09070bcd8596c154e08a711d049d2666923b498fff858b42d7d33499b2488d267c921ede9ea4c79cc12152d4986f487b626a9317e90b404952610ca1691065c4a5262f9a09d698a4c5d2c650121499724824fa7c93080d10384b9262f9a1ffe9b24c281c120e179b0b2d82a9c114e38209e24c298412c216809a24ca604114d244986008378415c216409824c5dd43f8e179b06834be2613e61df30439879cc2e16090b11a848e2667820c009ec4c32243e261fff04768fa2410e6170b044d8e5427d130c890f898582c2cd6091b048483424169a16c91f088304a69130c890f8987ffc10da0c6d168487e244be2170b0f19821cc2c16091b06848223418252d09864487c4c3ffe17290576824242f263e0993d08582a5c130801064485dac11d60ceb0439879cc1ae61fb30b858242c17e60909068485ca43f120931066489f424fe3080d0bf34efc6154e0c2710404cfc62ffe15eb048d825f4102535f18fee82d724be30c890f898a3c43ffd31f1842d829ea43e334111f78ccec414712ef1865a82d726de31f410b4049bc66ce20c269d78c7b8c17060ab29978c780c168522f185328274a79e31e2d05ba830043c5a33709c78c58d42c8128f18436831b4612120f185038781c5ee3179b052d82a9c184e3a7095b8c2dd466e33911049a859027ae308730b054b5c63ee216809ab8c296c3c0d2571844d87a6c10e6177304f98322c6d212e718efc8243a6ce30a5b06dd499c615f21ed09d38c2d0c7b020d429938c309c44e30b431a388350a58e3080d0f6f4d1c67b021ede9238c585415f236909438c7b7c60e31e2d1038c30d416e93fb18b8c859025f6316150f8987ffc2d661eb30bc94cec61802091d048c878646b630b5d05ac8590273630c011a08828e412b20d190b204bac6180217e10f708590275630a890f0a8224c3ffe1ded055285a9414921e4905b482d526163172d1f48482c6100209d10f68825043c4216809d98c30043c2a1743064b878dc3dee161f062f823fc3dfe1dff054785efc2e4a17e10f7085cb47d2216409918c27cc2c1628509e18c78742ffe1eab05f585ed4176a0cdd0f3e480c63c3a1f13044e832742f2527d18b408788415a12bd18b55826ac10e60d730b858342c46a125d186008590418220b9b0bcd85d6a7da316150b0483424138a0af09d68c58542f8a16f9142848b464842090a9e68c58543ffe16ab0f55826ac10e61e7306b985c2c3be608eb06858587446a208951b4848d4619120d09048485b242e521f889ca8c7e2414da179298a8c58543e261fff0b5987acc192a0a950bc98c94611361e9b043985dcc13e6160b06458a1461a1209091028c32243da209d10694833243f113b9190008590257230a5119c8c5a443f1123918b5587aac10e61e730b85877cc11d631918b0e886466d220a1c9f48c796c62022a909b48c32243da2249104e84aa4617360c5b0bcd8296c164e1ea71c104924611521ec90fc44a246164e0b129848c7e242f260c8b0bb987a6a6e2316150f3487ffa76230c01048e8d0442f420b591a10825d26a230ad31288c78cc2f253911848e835d416ea16b51a104f84615a6166c9708c24743d761fc705a18350c64233411051c82f742d7a0b5c9a08c78543bf20c389c08c35d416ea0d4305a182af41bba0b5c9bf0c30043f8e0c270bcd8296c17361fdb05ed8781c65c125e1860082a9c3d4e0da70bcd8296c12b60ddb05038316c187632e185ba85904638224e09670c7f6c69c3179b0fe349386104208889c70c300417b61e070f8482e841ae92f618fe38309c2f360a5b05a382a9c3e4e26c09eb0c2e6c18b61e5b0bcd8296c12b60b270f538331c4d812e6185cd8316c3cb6179b052d8256c44c30b270f538331c474134618636821b470c31f89057685e4a60c30c890b0a87ffc18d20a690fc449e8610e6089a9dd0c35cc2e352ba1850a82d5267431e73047548e86123a3a2104494b68618020a89055387a9c1b4e179b052d8256c1bb60c5b061d8f48275430c01054482c9c194e179b04ad82e6c3fb617db1e904a28618020a8905a387d1c198e179b052d8256c1bb6083b0f2d8f4863e1208890b2087bc46d81392185038a4862f360aa69890c256c13e231809f10c24742e260b1305518e50274431713058987d8c19c63c21846987c8c16b934218f1a82d7248431e730ef94e086123a08930b8982c4c11460aa31be0ca10411a527c184498228c2fa6164c99e0c5b8417c216409ee0c24742e260b1305518a90273831e95057287e2263830a890f0a825a41ad21f489b60c7ac43e9126c198a08224a7583171305898228c4a8122c1844982d1c3e8e179b052d87f1c164e1ea70b2185c4c162608a31f2049d0611261fc7061385e6c14b60b47055387c9c648125418fb18234a72830ce305ae4a5062e060b5c98a0c2c4c5c823e418b998234a5c83091d0b8982c4c3e462a41865e82d726483171316208f1061ba608d29620c24742e260b1304ee8a1062ec60b5c9820c7c4c3ffe0c6b044d85d344f0308ed0bc94ee0610e6176a95c0c7c0c16b933818439827ca47030a730af94f606123a08930b818220c56013981867687e225303165b04834c6062fb61f0890c0c220c11a53e81848e8224c2f061f8305ae82c0c11a532818b0a82e9417d20ab89640c5e0c16b934818b0a87de446013881848e833f416fa0b5c9040c247411260b4306a187c0c19062b0185ae82e0c11a523018b0a87d941b3208789a80c3004123a1e19048c8e0026203095b0663484063ce6088a9f00c785411260db305d98234a74030c01048e828e418721e19048c859643cb2380185ae8590460030cc71000c256c3cb5) (ReplayFast.packedGroup 6 0x2d158b0a87ffc13660a950f0f877fc13fe33789f0ac2474154e1ea70bcd8296c3f8e1f4716408350a782b0c5b160acace47c013415858a87c54152a281597d88896411361e9b043985dcc2c160c8b1cf24af962ed608eb0439879cc3f66170b04858e79610020c8906848242416621f3111924db962c460a189372c2d1c3e8e179b052d82c9c3d4e3ff89672c277416b934e58f0a88e243e4a2e609472c96e4121530e58fff82fcc58f20d73146c4dd9610020c89057587bac13d608730f3985dcc13e6088b05b987b443f1208510b404f9962f360b269732c585450520bc50bfb4e996109615eb12fc859f42fb13c65859082f6258cb0b9d0b3e8919615d608730af54a1962c2a17a5069887a5414121e050bc285fe2774b1e0b05398372a674b0ba5045c48e963f1217930b328d6963dca1e9492d2c30646d4a1ed905c285fe2434b1e150b928c2c45d6136a58f0e83064120a08dd0bec4ca9610020c890f8985e4c44b2089b0f4d85a0410e6177304f98322c640a1ed09392c200419121731069888c962d0209710fc44b4963c3a2c050bec4949610020c890b4085ac416420ac90664832e4404926258684882c412112a258568833242d61222584c283614184a08049a12c201413c60ab29c12c20043c3a1f6919e2480963c3a0bd90f6c82b74143127c58b6085902778b16150b7c85cda678b08010f0e85da43db217369ae2c2474154e1ea70bcd8296c140e1f4712224bb16618a3e0105a187f1c104e0c270bcd8216c14b60b9b06838221c3c0e3d449862c2a9c3d4e09a70bcd8296c2cb60a070f838316c2e0e3d458bba8a3e25a8b091d04498300c11be080d11c48c1143c853e458bcd87c1a5c8b08d305ae899165bd21ea69d22c24743f8e0c270bcd8296c168e1e071222c2d74196a16749422cf9e42be930458fe3881162f360b9a9fc2c296c170d2f858f0a87e0c102a164305aa8289c2cb61ffa9ec2c5e6c168e20f09ac2c247411260803060182efc107e3e4904068781c52d21e429d42c281c2f360b4705538f80441e12c858f718234a690b164306418234a710b1e15044982d1c2e8e1f470bcd8216c14b60c7b06bd87a9c79d208d30fc18e6626a0b091d05cd8316c3cb6179b052d8256c3f8e1ea706638f80448d12a058bff822fa640b08510fc448816173616409e02c21cc2e152c0592fc8a012680b25991dfc4901613a229990bec4a01618fa0b9c9802c2a3c67f223f89ffcc224c2e260b1306518950277f33c4904004afe6100a168499fccaee41a9d23f985e78e7641b32096e9afccc7e4112525f98f0e85f641a7a1ed898fcc5ccc11660ccc9f7cc2a6c5f612ef986008247451f20a350b1a830d418ea0b5d0b208243419c60ca10b664a3e6180216750afa82ad4158216409bbcc2ad45af1277992bc8590276f3179b05a34ade652423e0099bcc5854192a325117d84b5e62c82177512bcc2e442be939798fff8fb4411da0a1c90bcc2fd47cf30b43173cc221c10b60826933cc2ad42ce93a79850e858247a9208ea913cca484164d3c798bcd8281a58f31fff05f98be241ae6287986758287260f30aa90f7285e4a7f7316150b7c82be417ed27b9844782fa4115d2bb9854782fa42d5d23b98544878542d520da905aa496e66742161c9cdccce04119529b99dc0858726373091d044982a8c11462b009b5cc2a243c2a3cb90b26820a417920b549e5cc2a243c2a17c90b1482d5271730d2304824a2e61126171305898f704114617330fa38234c56730a5b0f534cce62c2a0af9047c87a3a5a730cc10684887a43ee539398544831345352178c909cc5c4c7b821ea3055182d1c2f361f3b0f5d87a6414713c39901c8b0e6164e08a70bcd8596c17360b47132c480e6123a089305898f7042e660cbd05a385d1c2f36085b0f5d85f1c740208429cecc58543c3a1f130fa18230c15860bcf04b785abc1a9e1f650f6282e942c8a0905126cc5f2c10e609ca946cc33ac2c3930d98644858543e2616730f398222c15361f890bc985e9419ca225896acc2a243c2a0c710424820a417922ba090acc2a24112609ad05d685e324cb30bbb10f84e9662d060bdd051c4c96610b609ba912cc58543f6616730439879cc12560a9b1ff44c1661ab20ae30ba24fe6617ba1e9897ccc2a0c2d7137999ab88309a4f33084b0625821cc14e616cb06e58b6662ff209049accc21cc12552599843987eca7333081506bc4a6663be61e73052548666186608d29f4cc24742e260b131c1082a8c154e0b5d0bcd826f43d7634109a4cc78741b560aeb0b0682e742e6a30409f8cc58542e0a09cb06e5821cc14e6089b06958ffa27a33161506cc87d94643125198b0a87c4c13e60bf30439835cc1136172b17d885e4c19ca1e94990cc5854174a0be90f6c8d06610960a4b0439879cc11360b2b1ff4cbec43d292fe98bff8afa4191e1efd0b074afa62ffe09fd0efe8337a7bd33e0105a14b7a614b61f469af4c7adc2dc60d769cf4ca5a43e4d29e986708590263d3179b0fc3487a614e61e0a9f74c29cc3bd52ee98afc877e417ed26e98f5d8796c73612ae98400859841ac216809e74ce3a43c292ce98f0a8378c2fca31689c74c320c16ca1eb89874c2d84121222d10f684bda611260b470fa388b042f360a5b059387a9c162617130fb18f10272d30c7d17e44a5a614b60c2698b4cebc43d9a0cc5055a87d626cd3091d0bce8224c3f260b031254489a6123a0b1312d485c4a68d317cb06a2491a6570216429c34cf7041a8528698fff877b43c6a0aa30b8982c9c2e4e179b042d85a1c1b0e1e47068685db42f1925a9855182b8c16b929a98614831c263531fc7061385e6c14b60aa70f938e082755329490fff4aaa6101a20f1156448aa6123a0b7506ba878d45de124a984218590a71530a890449836b4175a0ccc9f94c2a24169217490bf38203474e12b298f0a8255418aa2e290bef87ffc2c5a0c2d0be682bfc137e3429063f4b8a67f9216ef0fff858b4185a17cd048f877bc17de34299f248d1247c4138298b2d8229a5053)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc89068482424586a1e2115124910e10020c890b0a87ffc557a2603057c881543da209d10b488820c2c3a0a1d1b48895c41152170b0f858222c10e60a730f398582c3e56327d0505820d4104a17c5043687c34786220310b048788472f120838400832242c2a1e1d0bff85dac11d608730f3985c2c12160beb0fc48eb4410a20d290b4082424153a08250f3e4980e10020c890b0a8787441fa0895041285f1440aa1ed104e88ebf44bfa1f6b0475829cc3ce60cf31e1882644153a0cc90b40878842c1125fd864487ffc2c3a0a1d0f648da441322170b0439823ca75fb1fff0f058242c14e61e730679822ac11d60991041a831b42c3920fd840087ffc54ea327d043985c2c50fa1681047b82bdc4cfa1e0b0485829cc3ce608ab0475820d45cfb161d106e828724cfb1fff06848b9341211327d8fff8582c3e56176b0684820d43e1a161c943ec2004191233bd06848242412e21e210fc48332415a133bd864487ffc3c16090b0539879cc19e608ab0475820d42c3a0c6d0fc48264410a20ad0955ec2004191216150fff828043e820b4104e882b44112a08f906848582c121608730f3985bcc11d621b5050e4f4f615121e15048e82e6c3fb6097b05a387d2467620b5d0ff285e0c16f13a3d992c85b1a547b1e1d0f8987d0c11860c12961ec2004191216150f0e87ffc13e615f30ef982fcc61ca08730539879cc1ae6082504e285f141816170b04558242c19d63c310b0e82874113a0c9d054e878f441ba0835121a828042c121729057887e2414da3498906ec7ffc18da086d192a4dd7610020c890b0a87ffc2f6a1fb51d768ae741baa0bd51fce827cc2be61df305f98c39410e60a730f39835cc178a1fb30ff98242c19d616810b0e85c842c1216c90b584fe762c2a33ed044a82be454ea2df495cec20042c2a1fff1ef689c7413e61df305f98c39410e61e7306b982254138a1fb306058242c19d60a1d1c4e85a047e5a17210b044e27610020c89050087d042c12172906a682bc24e3b08010b0a87ffc67da0895057c823e454ea3eb5127a8ec3410e61e0b048585bcc19560a730f39833cc115608eb0b0e828747fda0a0105a0822d415a20ced0b284ffb610021fff0b40820d41a420c6d1a7a4cfb6100220551b764f7b6100216150b858222c10e61e7304f98fad42ce608951b76c7b447d1a09d09d76c2004191216150f0e87c4c3ffe17690fb4823a411ee0af7048085c043e3a0a9d1a668db34112a0d150b8a82094138a0bc5103685c2c3e160c8b0439829cc2ee609f30f9585dac14161e9b0f68820d42c3a0a1d0f86821b4115239790bc9481b619121f130bff8f4b410123f2d0bb587dac19d608730539835cc19560c6b0f0d833cc2e9608ab040d82fcc486a1ed104e882cc42e1a09910fc4822e411520903045a8324c16c61f4c9f96c7ffc2c3a0a1d0f868da44106a15f30539822aa7a5b0c890fff85824745a161d050e8da442e520d4d04f98fb4410e60c0a9d16c32243e2617ff0fff85dac3ed60ceb0439829cc1ae616f306058232c183608ab04358586c17e608350f68834a43f120af10636825342ca2168d063c82c8c192609829b66cc3941a12090912a68585415f23eb51e0288142699b0c890fff8582c3c16090b0439829cc3ce6170b0655822ac11d6161d050e820d4116a0c6d1cc0495363ffe0d0904848fad410e6170b1726ce93414e61f6b1c5a4e93619120cf30455820d416621f8904c8834a415a1384d8fff87fd4771a204d8fd9859cc10e61e7304458c8c2771b080117468242c1a161e7306b9877cc13561ed104e885ed43f6a3e8d86908f7d25d1b0d090484882c43be61e730f558ac32451b1fc704138309c2f36085b052d82dec19f61f270b428244c15c608049386c843416b93b0d91868ac362f6a27f50fda48c363ffe16ab0f55821cc3ce6170b04758e2d2621b1f1904dc48436168e1f470bcd8296c3f8e1ea71f008250a641b1e1505bd87bec198a0ac5061287fe2701b1f1905c8826e2601b0cc504024803616e21f889ffac78742f3e0c5f05ce49fd610020d09048487d0447eb17210b404f7d61682168096fac200419121fff05ea85a042e420d21048482b443c16090b0539879cc19e608eb04c88b3d63d92161c9a7ac264415a124f58fff87fd45ae928f58f0a824743f8e08270bcd8216c16f60b47067d82d7411320ba311124b5d661ca2a751f5a821cc2de608011a3a881d42f6a1fb5068487cd46de12a758fd9859cc10e61e7304458b2d268eb1fff0f558f3443ce608eb050e481d610020c890fff8242c1a161e7306b9823ac13560a1d0bda87ed43e6a168105a082b44436b08a90b284fad63ffe160b0f9585aac2ed60d090fda858743e1a2434965ac7ffc2c16176b1c5ac83542c3928b5849c87ae2616b09310fc4482d6606a0c009f9ac5dc42d012f358b05834226e6b2d35199a49cd616f61efb0ffc85d12666b1615067c82fa44bf12d3584258592c10e60d730fd98c4d62e160d0b161a4f8d610e60aea971ac5fe43c093635848d87c6c10e617730fd985c2c16162c35868489c9412112435840087d0410692835841285852606b0aa10fac480d63c2a09650fd8836126fab08010b0a8582c1b16084b068482f641bb21741186a4975610021615044d82a6c3d3608730f3985dcc2c160d8b0425859cc19160d09048482f641bb2174113928c35619f20a18906ac8d4414393f5585318bd563f8617929baac2d1c198e179b04ad89ba266ab091d04498200c18061e429aaac300413c229e89caac2e6c18b61e5b0bcd8296c12b61fc70f538331c41012a558ef98274264ab0c890f8987ffc2e16089b1c304915614261fb304398246a60ab23910fff481563ffe1fb30b39821cc3ce609f30bb58222c632123958f0a82d1c3e8e179b052d877ec107631c105aa48656180208930fc18fa0411a60b47066385f4c1ba6179b04ad8261c3cb633150b204a2567cca1efa984acce942c2920958b7c858527e2b17ff0425857ac3db20bd9060c859f2662b0c010b60827042c99) (ReplayFast.packedGroup 6 0x17bb05bd85a1c3f0e0b4705538276c2c760a7b067d8791c174e1e070ffd8243416aa1765101d8c2ac4d5616350b6082dd240770a891ded87d24735617b114d54ef6e18020a890b0a87854123a0893060a88ee43f520be50ff28234c18de09390567830cc3d7216b90fee82e441bd2161905ae823e42c820d0f0b5a82d841b320acd0f6c87afc10960d630478821cc68d13d5b860087854123a1fff0ef685e5417663e01055385a9c3d4e09a70bcd8216c14b6165b0f6d831ec11f60a070f838591c3f8e162704fd8316c2ef61f47043d85c1c3c861775164d82e442f221641053882db43dea0a3505ae85e8c157a0cbd0b5e85a141aea0805065083312593737eb048e4d26e3c2a091d0fff877b4725622eb0bca82ecc7c020aa70b5387a9c134e0da70bcd8216c14b6165b04ad87b6c18f608fb0f838311c2c8e1fc70b13827ec18b6177b0fa3821ec2e0e0c3b06568790c2eea33eb05b685e446fd71eb904dc824e411322c8099f5c30041512091d0f7a877d4146a16350bc882d742f4616410fa4829c4197a16bd0b42877c4601922eb860082a243c2a091d0fff877b4596639550fe38209c184e0a270bcd8216c14b6165b05ad87f6c16f60d070b4387e1c168e0aa704ed858ec14f60cfb04438791c174e1e07052387fec121a0cad05aa8aaac10ea0a75051a858d416ba164113558a6ac73561f490fd488ee4175209cd04de87e82735717910f144a6ae11260a710bc8826e476e6088510cc49aae7a560a7118554aaae18023cab1bbc879d279570c0114558f4ac615616c105384a2ae2eea1ef49855c2a243c2a08930fff877b47a561f4905b682f9417a62bf89e95c224c2f220d6d1db98234a72570a890f0a8224c186a362b1d798b2ca6c570c01054487854123a17951f0082a9c2d4e1ea704d38369c2f36085b052d8596c12b608fb0f8387f1c13f60c5b0bbd87d1c2e0e0c3b0f2185dd43dea15f504b683634171a0b910fa4836142d0a1641044c8201416ba15f10bac832f4198928cb85448224c6296254b1aa5826b4175a17ad04df87cbc186a0bb10f968d82a6a972e4b15254952e177e2d450f968d61262971fbf0f5787cb464152e4b8f0a8355463822ce116594a92e54161f2d0f1f4892e18020a890f0a8247411262cb31caa87f1c104e0c27051388e242f36085b052d8596c3fb617bb05a382a9c2c760a7b05d38781c3ff60b551385824e43d7216b905c885e44113216410fa482d742de20c150b5a85c2411a61e750442833d41865270b85448785411261fe5040a87d2411a609b10bc8835b43c51290b8bcd8296c154e0c271705cf8045965360b8f7a87e3474173f8506434a82e4fe637f29905c2474112616c304e18370c3f7e0c3505d8831342d0a178704ad85bea6fe73e011ef949fce3d4e0a5b062d88e2471c225e09ef9cb2cc72aa0c2711c48296c71c237e098f9c84043dd521f3844c82e8c18792ef39eb885f2a6de71eb914a182d0a75e71fc704138289c2f36085b0b2d87f6c154e0ba70ffd886cc16aa08d3060a8edcc2f221f489db9cbe145ce6085b0fdd829ec51692d7386008247419aa16d50f8f82a0c1b220c0d14224b9ce3c2a089305fd8209c16aa0cb30b21489ce7742164a9e39c3004123a0cd50b6a857d270e70d730b254a1ce13da08689839cc1542f6a33ed0fda4bece18020a890618828c41a920937062b8f804190a0aa70bcd823ea73671fff043088aca636717611e59486ce3cda3dc89f59c23ec19f6179b042d82e6c13763555051c48ace3fea3cb39a3a8c8ca59670a83040682d0a496708930fe38309c144e179b052d8596c154e1f270b9d87fec16263ab112a04f4ce3c2a164f04df82bfc2fbe17b31899c203442670c350541885e25c670c910fc44d8ce10020d0912298250415a132338400832243c3a1fff1bae8b90c176a093d1c49828045f263ed304f9877cc17e608730f39835cc1956090b067582874116a0d4d06768c2d42c113ed38400832242c2a1fff1469822543da209d104a0832443f120d2904548e9e251a71fff165a821cc2de60cab19a982b4448a6365314724cd4e10020c890fff8250419220d090fc48242c3ce608eb050e833b4116936538b0a87ffc48a6090b0f39823ac51860a1d047c8fe4a48a70c8906848242412620d290fc44fe4e436a0c8897c9c2004191216150fff85c2c3e1608730539827cc2c16176b0f7982aac143a2293044a823e41a12090904a085ca42ca20ad09149c200413a20941045a835342c1138938fff8fc4c2e16236314dc4fc4e100216150f0e85ffc3ffe39e30b0e85dac3ed608eb0675821cc14e61e7306b987ecc2de60cf3048582fac17e63ad1140982254104a1ed10f3e834843e3a16809409c20041912161518a18342412121701102882be411f235e30568834a42ca135e3864483324132139e38400832243c3a1fff1d518de8c61ca2a75165a836e4584608730b8087c742de63e231db182b443d9209910679829cc3c161f6b106a4ed8e191221a30b448594246c708010b0a878742ffe1fff0b8587c2c111632a30439829cc3ce608f904f98582c2ed615eb0555859cc3da20a1d06908948c2d0208250be287c743cf937a38644858543c3a3aa318728a9d458461f1d045b823e43da209d10f648868e19121fff104187e2411520a1c9d51c58542f8a30229951c2004191216150fff85c2c3e16088b0439829cc3ce609f30b0585dac3de60aab0b39828744a4608950f68834844369252384008b08c1212170106a6822d27c470c890b0a87ffc15f224710f6882744143a1ec910414b08e100216150b4089d0c1a4226709811c2004191216150f0e85ffc3ffe0895041282f1440aa28c30f398202c12160beb0f3e83474163a1f1d0b4085c841a4216090f6885b2413e60bf30b58821cc1ae620dd143c4a30e3ffe1df30475886427e870a890fa4879447a792743840083224628616810f058348414e60ad1067987b241321294398f88209a62870801153a88fd412112e438f0e833741b6a2c3d12214a90e1002))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1640900fc30043c2a0841052087a04565e16c5052a85954132a09250612878941a4a2cb3196487f1c104e0c270bcd8216c14b60b9b0fed878ec16f60d0705a387b1c154e09db067d8221c3c8e16c705d38781c66de179119bd4cdbe151208930fff877b43e920a710bba8b13c3dea2e6f042982db25cdf0c0104028c13c130a1e751b88837a4113208610650822846e6e0869061987db43f5a16bf0b0a878743e261fff04d9820742ed608eb0439879cc3f66170b05758242c14960b1b151e8e2bc495e169d04c98364c162e1fd71cf2836fa495f089f14574e2be778a38249457c9cbc172e0d0f04078299c2e1e39e49397c58542df22d249597c78544b9e2cb30bd983554157e3e01055387a9c134e179b052d8596c140e1f070b2382b1c3e8e17071827879d42cea16e11a4d4e0be2c2a1fff0bc88d09c150a1619141a85a3c2cd216f905b085a14150a1e3106f48cf1a4b9f0a89048e8224c3f8e082706138289c2f36085b052d8596c3fb60b7b0f7d8341c168e0aa704ed833ec110e1e470b6382f6c3c0e0a470ffd8f93c2d860dc3042985a14529e1791061482fd2529f1fff0ef68853e16da28aa9f27c30047c02358f1827879d4194217750afa85e44631d2c4f844987ffc3bda15f516c787bd2609f091d044987ffc3bda16b505ae85dd4113215f50f7a830f45b1f179119874d63e3c2a224b05aa89aac5155318f86008785411261fff0ef682e5463820a71144785a842f42177505ba87bd4661e230e9447c30043cea1675055088c3c515608930fff877b4661f0bd305b648c3e123a1fff0ef6836142d0a0899040282d74198a228d05f1832b26c1f091d044987ffc3bda0a030b0185d4c18a6335504138216c14f608870f2387ae43dea179105b649fde161a1f3f0600824747d2e0d9105c885e44167e2277056a85b5414be0a4114bb8abdc140e290b0f034abde3cea16750f968addc2f360aa71f008b2cc104e0c27042d8296c19f608870fad8f5da76ef161906c24adde2eb608fb0f838f5de18221ef50b0c83634171a0d8494bbc78542caa09250f128b2cc184e0a5b0fad8781c18221e74913bc300415121e15048e8224c3ffe21d70b62829542caa09950612878941a4a2cb31b8887f1c104e0c270bcd8216c14b60b9b0fed878ec128e0b470f6382a9c2d8e0ba70f03886cc43e637370f618270c126e0bff0b2087d242c5a23c7151b4dcde123a0893046982d742dae0c010544859043e920c01044982e0c2d6a1e75065082284154208690f9982ef2546f0c01044985d0c2c6e085f0fbf8794c1ade168f05ff825fc5ef608f106b182d843cea09090650822842c160869043987db41b560c6b0b0687d3243af0abf060082a243c2a089310ab87f1c104e0c270bcd8216c14b60b9b0fed82dec1a0e0aa70bd3833ec110e0ba70f038f804436608d30b6b859043e923047060a8e4ac3d523c4690abc300415121e15048e8b2cc3c860d551f0082a9c3d4e09a70bcd8296c2cb60c7b047d8281c3e0e0c5b0fa385c1c2eea1ef510cb830c414622fb30b42822641b1a299785ae82af42ce921979c9588dea7d2f0a890f0a8224c512e09ad0beb8367c19fe21331e9985ecc2caa28cb13634a25e5fce3a17049b8cc5a7e2f0c7b053d8dc5e2f36085b05538209c5c1533179f0b85e6c3e0e1fc70afa8b2cc7c0209a70bba8596c2e0d3e17868382a9c7c0226178bba8a112742f0c010f0a8cd9c7bce1655165987f1c104e179b042d82e6c14f6310d0b204bf9e1802091d0b6a8297c78e6284515bc87c1a7bcf0c011373826e43e32164105cd8316c2f360a5b0f8382c1c66f526e786008247411260c7b053d859ec2f36085b052d82e6c154e0827057d85904596608710f8c8f8042d860d8499b3c30041482216718b38b19c6c563e011c908c11a62cf3c670f0a4859e3c2a091d044985b0c3d8609c306e18794c50ce3c678b2a8b19e5966304914224919e2f360d070bba4a19e3c2a36a7165985e541aaa21a70bcd85eec684e168516d38ba9c3d712da7853d879ec10b6095b0b0382a1c4c4d21a7847d8b89c2d092ea79a53824e26d4f082706138216c14b60cfb04438781c4c4e16849a53c30043ffe1ded0f21825e4684e16850fd88a89c478e2e270bcd878ec1a0e094717bd8cdec13da088704348216c194216070f3a4b89e140e1f071313cc11c171a0bf49513c2a247f8e1f4918238f1e43fb53427847d82bec2f360a5b06838321c66f53fc7854487ec4171a1f4905fa8f9143fb533c794e383422478f1e2d055a877c4608e16cd18f48281a538f160b0685821cc1ae60aeb0b258b4924d8f1e15059f8be1c1aaa0b9516598e5543f8e0827061385e6c10b60a5b0fed82dec1a0e0aa70bd3833ec110e0ba70f03878fc18020a890449830d466f60b910bc8859043e9230470f54834bc436608d31e23ca2ac171a0d8d147a85a14170634249823c30047c9216a10b3a4be1e18021e15173d82cbc186a2c0716598e5543f8e082706138289c2f36085b052d8596c3fb617bb0b4382d1c154e09db045d829ec1b0e0dbb0f0387fec16aa3c07158382e445a0e16410686878b44cf12b0784498c4cc76e61e6d04694b41e15121e15044982e442f220c710fa4830543fca08d3049c879b42d720a4d04d185a62780f2eb110f84b01e18020a890f0a87ffc3bda179506d98f804154e16a70f538269c1b4e179b042d8296c2cb6095b063d8281c3e0e1fc7049d8351c18b61f470b83830ec3c86237b0f168cdec172217910b2087d245ef61e7506508228450e52f7b860087ffc3bda0ba104d08a1ca66f717750afa48dee1802091d1f24859d42d420abd0b2082d7417220c9904dc4b9ee1802091d1a4d8b2ec186a2bbb1f0082a9c2d4e179b042d8281c3f8e0c071f24859d43c8616a1055e8bb143d692bbb86008224c596639550fe38209c184e179b042d8296c154e0ba70f03886cc7c921675046985a8476e63cbb85c88590259770c010b0a87854104a3d5b16598e5543f8e082706138289c2f36085b052d8596c3fb6) (ReplayFast.packedGroup 6 0x42918f0e85dacfd0208eab648c227ca9214c9184998284ae9232dc90fc45524610020c890f0e95c4485820bd93a6085cf42c221e1137b08284afe2316150f8985e4c13ca0c650f4a55c4610020c890f0e87c4cb0820b9d05ec82bac2dd61eeb0439829cc3ce6091b0fc58332c15360a130b0987f0c2f2609330b198798cc6821e11048882c042cf20a58b708c7874133a0d9d044b828dc193a6340bd08c20043c3a1f130fff92684a7c2099d0fa18330c112e0a37058e83274547a5841048d8346c163617d905ec821cc14e61e730fd985c2c19e60b8b0435877cc165608eb28109a08418da168104c88248419a153e18400832242c2a1e1d0f8987ffc91c20a8105e887f4410621e012bb08246c1a36171b0439829cc1ae60aeb044d8366c17160dcb0455821ac2c9609ab0bec82f64eec21e8d0b4687b7410da0b9d050c85e4c3faa1f3d0b9e82cf41a0a17b5048a82fb4166548e18400832248ec216110f0885804aec26f61858d879ccf601776186118db92aec316130611934828ec31e1d2e509f58410e6084b048d82f641426173d35e05f5863e261fb30b85836ac15d6089b28309a5842c2659a117aa5a58610021e1d0fff8346c1636171b0539879cc1ae60cf30435877cc11d6164b040e85f6417b274610b408316412420b9d061187b74131a4c619af183342e8c308010f8987ffc2e8208c10546826343c1a1fc313c05418610020c890b0a878743e261fff0636821b43f1217930f72966841a360b1b0b8d829cc3ce60d73061582cac2c961e950bec82f642cca0c19040c90604173959a185098298cd78149a18b0a87c4c3ffe0af71c128212c18960a4b0b25821cc14e61e7306b98226c18560b2b047585c6c142616130fe18588ce8415ca18400832242c2a1e1d0f8987ffc2eaa08d50fcf834042e3a4d21048d8346c1636171b0439829cc3ce60d730b858226c1716086b05958592c2fb20a190b1187a34191a16c90b02821b4c3814d218b0a87c4c3ffe0a130b0987f0c2c464621050c85f6410960c4b0525821cc14e61e73044d830ac165608eb3a10518862c2a1f130fff8362c1716178b0439829cc3ce6089b069587dac145674218bc9824cc3c661e95040e831b42cc96821840085d0411821e8ca810c2004191216150fff820742d1a0c8d0fa082864156216050fc4832a43d296bc18644858543c3a1f130fff8584cfd820c230fe18588c18da0b9d057587bac10e61e730415824ac11160a9b11d2587063f1235a50bc95fb063c3a1f130fff8284c2c260c230fe182e7415d61eeb0439879cc2ed60a9b1288820728583164b3c60835cc3f86171b0b095d3063c3a0bd92bc085cf448a978c18f898212c2c96087306b98226c2e36179305318284abe831fff0ffa8c1ca9e830da71d385dd063ffe1ff5102a59d0671023a70a3a0c2e6c3cb6179b04ad87f1c198e388105a158d0610020c890b0a878743e261fff2c2085f6417b217e93220821cc1256176b048d8a8f41426161305ce87f0c2dd61eeb04f5829cc3ce6177304c58222c15360b730bc985a0412661e330590824843d2a081d0554827243f1164418f0e82bac197e0b9cac20c78741096164b0439835cc15d6171b151e82e72bf030c230ff48584c44e617d8abc0dc604100167818400878742c16084b1bea91a0412120d090bec82e741642174136c0c27ac2d02177305b9556061096164b0439835cc3f6669818b858342c73c971818bec82f642fd24181862c85a02fd0308730f3982bac14960b1b05ce9aa0417b146818f0e8246c6faa6a818b9e8284a9503081d05ce94a067c6a176ab140c7874ec0208730b058246c547a0b9d0f75827ac3ce617733700562063c3a17ff16325220610025b01043987ecc2e1608cb0b408e79418a2090b053c879cc2e727b018ef983342b603080104f98582c1a120b31228085a0473ca0c510f858334414e617390665829e28a030c890b0a831cc2ce60a730f398332c11161f89052882b943cf16e01844582dcc73c976018f0e87ecc2e160aeb1cf282e7416162a3d0bb987c6aa4031f31169c588063c3a337f043987ecc2e160aeb1cf282e741a16387312fc5e0064e1a091cac00c20043c3a1fff0bb487da4136e0b77047b82bdc2bee167706ec8212c1496164b0439879cc1ae608eb068585c6c1a121613059887f0c111a26ff992a8207275ff305519194abfe191216150b858232c3f120ae50528859e271ff1f13044d8366c166617929fbfc2a243ffe1ded0f7a857d414520b6c99bfc5ffc74c9237f868385c1c2f36165b0fe38269c7bd1297f860087ffc3bda16a1055a832b416e9267f860087854123a0d390afc879947f7e0ae90f7487ddc19ee09f71f8b85ae27f7f27f71b0782cfc1802091d100f89f7c15aa16d50fab8297c2f022fe71f4f836442f222977159f85e6c154e3e0116598209c184e085b052d8276c110e1e470fad8781c589e1e751d9f8304414e23b769d9fcb92c627d2b3f8f0a87ffc3bda1f070b2387f1c3dea2cb305d982db2627f1e150fed82dec154e3e0116598209c184e0a27042d8296c2cb608870f238781c3ff61ef50f3a859d416aa0b09185549f7e18021e15048e8224c3ffe385f04928f57c2e8616c306e1824dc2dee085f0b7f8214c3f7e221f165985ecc17fe082d1c178e37c663e16849c6fc30043ffe1ded06d88590417360c5b0bcd8296c3e0e164705838853a7abf0c011f4f8897c443e2cb31f0082a9c3d4e09a70bcd8296c2cb61f07062d85c1c5af1225f860082a243c2a0c3105188a17a70bf16d71b4f4a17e2d0a0c85044c88e7c2f361fc70b138b2cc2f660bb30bd148e7e1a0e0aa71f008b2cc104e085b04438791c2eea2c4e9f4fc23ec6e2e0cfa9b4fc30043c2a091d04498887c596617b30b2a835546592361f0ba185b0c1b8616f7042f85bfc17fe382f1a8f8cc7e11f634270bcd82e444409351f86008987c150a1f190b20829c41736179b0f6d4d87e69363d5a930fc2474112616c306e185a12443f0c010fe38209c2f36085b05cd829ec701a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc391f24835d417ba16bd0bd08d4042d0562698600991a495a20d43145c9ce243f0208413814591a63c2a1e1d0f89858942e4a0d2529d4836743e8608c3056182a3c2d5e096f157487ecc18e6087305398272c3f960905056c85912a75308010f0e8bec444b2089b04398272c143671a90bb4833a43e3a38b9055b5a6a63f8e20453d445c6a655d2090ea8d4c79842d0161a9860082a243c2a6b290618858c412920d490fd38365c3c6e0c49059b8bec444b2172d044d87a6c10e617730b058322c89520d25161a8315a895308930fff877b495a20d4305a18a2e4164e17270bcd8216c168e0aa706c38791c74e231b9042685f4c2ed96b298f0e87c4c8c920d9d0fa18230c15860897064b8587c11fe0b1d064e877fc2e5a6c290b058782c10e60a730fd985c2c2f960dcb251492b441a8628b9059385e6c168e0aa73514ce9c4187d4a298f0a858941a4a096f0b57879144e4a0d04b614c7854c792090906849c0a42e4a0d25054785abcf19247c8b814cc2c495a20d43145c82c9c114e179b0b2d8201c168e09072cd851f2619121e150b12825bc979309090698835c43f1163c99d988869410020c890bff824241a1278c92e6487ecc2ce608730f39823cc13e617f306c58212c169615eb19bf8252c2cfa174105ec94b242d5e2bb9069887e241a524c60a964c78541a4a574925688cbc2b9931e15161a85abc1a4a4ad106a194d24168578c9840085ffc2e16088b0439879cc109615eb19bf859cc2cfa17411e3285a02ae930c89060285ac414320cc9065c878e42f720cd0a9a4c200419120a890f0a8224c586a16af06928c2c451720b270bcd82d1c154e757110408fa04125208490fc4974c412621f930b40993442ee2096ea324c2a245f627691112c8226c19360a9b0f4d821cc14e61e730bb9827cc2fe6160b053582eac1916160d32c48284416921749063387a5c2e5a5b8925688350c51720b270bcd82d1c154e3f28adc4c78541a4a2c350fb35ce26123a0b27045385e6c2cb6080705a38241c1aea22a93e585962610020c893144858443c220cd0a4c4c224c1a860b430f418780c2cf25d5106b38799c3f060c830f818f85411a57a898fe38309c2f360a5b05a38781cb1e162898f0a9d7c414aa0995324485ddc15fe0d25325859226ee1215f73c44c200419121e15161a824241a1209af061282dbc2ee20d71185a85a02ee131e15048e8224c2c4a1725069285cb4704a7b31288482e6c3f360c5b0f2d91d042f36085b052d8256c3f8e0b270be387a9c198e610906a15442684124e08b084cc6e47d021e130b99832f410854e09840083004cfe20c3510788c11c2c821e410b408b0d41212177104175082619120a8905a385d1c3e8e179b042d8296c140e1fc70b6d824ec10761ea706a182d0c469224492ef887e2411921f4923f899fc6586a092ea3f8c224c186a304704418865411a609510459821a43ce20908aef8cb0d412120d7104175d7c6191269b1049485a24c3626ef105a385e6c3f8e0b2706a185afc2e5a09ef145c5bbc618025f71048f857dc91e254f126788309c14b61e070b1f830d4608e2c350684859043c8216b0a678c350cf1e20b42aa78c78b41afe44f185b882422f1e368f10b1f563c656e20c00b478c83c4c66148f185cd8316c2f360a5b0fe387a9cd5a15f718b9691dc41a8675711ee08f994173547718fff8309c95a20a5b0f9382c4c44d23e21063182ebc17de0cf126b8c33b43e99757185448247411260d4305a18f704164e17270f938229c2f36085b052d8596c3fb60b7b0f7d857ec100e16870fc38251c178e0aa704ed822ec19f60d8706e382cec2ff609072cd898cc45d62244911c48eac4637220811f4087d249f621f93065985a0c1bba36b8a7d8c3004123a08930fff877b411a615ed042185f4c16060cbd0b5e82af4662a1641054c83284406a1ecd0ffc83434118a43d0acd8d4ac4123969b1864487e24119244b130d8c5ddc15fe172d2e588350c16867ab105a385e6c164e74b0bd58cf704114e165b048398cc42fbd52b186ba8e44479e27cb1855e87ad2b9630c27052d87c9ce96317130f51992c6586a1f2ea258d7744fba2172d2e98836dcfe620c27052d87c9cce617f3186a182d0cb6620b470bcd82c9cce6317130f519ecc6586a0a2ead98cf704114e165b048385bbcc663091d061a85c0c532d5d31854487854123a0893185892b441a860b43145c82c9c2e4e1f27045385e6c10b60a5b0b2d87f6c16f615fb0b4387e1c168e0bc705538276c11760cfb06c385fec120e1f4910408fa04637208d304218d9a43fa617d3065e85af4157a23b90b3a835d4126a21a511c482a648fa20b55190687aa497a147d185448785417ca1fa925e8c20143d9a0a85068690f465ab2084cbee8c57dcc5a15dd184498354cb5a259d10b5f557461802091d068c82c646b6159d1848e85cb495a221a506a182d0c170628b905938229c2f36165b05a38241c16ba0ddd05ba56b46704a62d0b568d9d042c7d4ad193a08c6a45ec2210cb168c2004191209090684824c4199216810f1083342c9a308e3058982c9c2e4e1f270bcd8216c14b60abb0f7d87e1c168e17a706e38309ca7223a7105a18a1a42d055b51848e82a9c3d4e179b052d87f1c3e8e294105a15754610020c890b0882444197155518b0a87c4c1a560d1b264887a52d2a31e1d044d82a6c10e61e73042587baccb220bd90bec8359c2f3239c8b328c7fa42fb14651860087d64416a17a106ba529463c3a1f130fff82b4c2f864a80be28c20041912091b0f8d821cc2ee61fb30b8582c2c3f120d0904849c14612622d70a828c78743e26084b0b25821cc1ae60aeb044d85c6c2f261613050985f0c12c60b9ca5c8c5f643fd24390a9c8c7bb417e22ce8a1c8c20043c3a17d905ec85fa42f320b992748596462ce60a4b0f7585f643fd25690a4c8c20043c3a17d905ec85fa43fd208590fcc93a46db020b9cbb48cd0642c2956918f0e95e041739469185869e844bf026e1131488219c132e5800b148c2b5cd921) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f45bf4c87872ee8b2389366c55d16f2f24ad106a188204b68b2279145c5ad163c3a09f30ef9821cc3ce60aeb0f5587ed4da8b0a7d043e82e72ea8b09f30ef9821cc3ce61fb3048597612d28b1e1d0ff485f643eba08b8b0a2c5fa415221f38bf22c5afc3c2a1e1d0f8985ffc1a5a6f0506ce87d0c11860cc305618325c3c6e161f058e832742f7e1e7f2c2294214ff0a167d0b9296a14151d5845864487ecc2ce608730f398582c11166304bfc2c5ffca10a167d2d4282a3cbb0a7d8505cd8316c3cb6179b052d8256c3f8e1ea706639a8a2fb0b2eb12ac25761610020d09048487cc45ae155858b058782c10e60a730be58372cdd0a096f3f4285abc11620d04bf42cdd54b20a0c3eb742c23c43c894e858fe38309c2f360a5b05a3836ecbe095a8584009a2142c161e0b0685821cc14e60d730635821ac2c960bd90bec9a0842d021f710f9082332d10b39e506849e324121150858af585fac10e60d7334c057c165d625e04b782c322444b22fb1044d87a6c10e617730b058322cdcf2167704bb98c161a12090905b882cc43f116d05854882ae29a0b0b9b062d85e6c14b61fc70f538e9c2b20b49e9170885e6c154e3a7106138296c1b765e059a089574414714e058600828d42e325cd90f3a5181610020c8925bc9f014a00a0bd105c487f5c146e73d8be02c32243c2a1789058b8225c182e169717d883494113617672402c21cc11622f34a802c32243c2a1f1333fc83294136e081f050f97e643c3d67f98f0a9afe42bee172536dc5afe63c2a1e1d22fc83474113a09ff06df858942e4a0d250b378223cedf208aea2fcc78543c3a68f90b1285c941a4a7bd92d7c82c74193a17bf054785abcedf308b1169a83424d43225990b0556be644b22fb1044d87a6c10e617730b058322cdd3239e50597533e61802091d0fe38309c2f360a5b05cd93de2d1f31dff112c8bec411361e9b043985dcc2c160c8b3c4453de6168e1e0705ba835d4146a163505ae85ad42c814b798b5f9276487b271d9040b9e5e4a4f20dd10fd38365c12ae08370f1b965e2f2f374d90449565e644b22fb1044d87a6c10e617730b058322cdcf15e7984418f902dcf339e50f1f539e65c661680bb3cd29e413a156798f0a8b2cc15061e6504138c7c43d714a79854885a446549527997589d1e4164e1f270bcd8296c154e3270ba3cc5c4c16260bc3063198f643f8e0c2717b089d042f360a5b05538781c47424d59372c956e4f7720ce704db986e2f77308010644902e4db7261b90b0887844162e0897128c83342db7308f7057b9da44704955b984008322417a217d10fe88295c10ae1e45126c83412c3730c890f899b2e43f6608730b0592ae4194a081f050f8203c185e669906d752ae6817209090478835c43cfe0a7f186c85cbad9730801060082474c27278010f5e859d4138216410b1085a04aa727f39205cc59bcf7b17f39b39c85abc115e0b2f17d887cc4a7b167398f0e87c4c2e626e990b058782c10e60a73044d8372c1a0a1705056182064111e2fb0aa9cc32243e260ca50af7830bc1b5e1f31374c944e6774a0d04b09cc20041802091d0bae85f742cea16a10b20879042d027c390407830bc1b5e1f990bb89ba645de60d44be1cd10e4111e0a8f0bfb87fdc5f623e09374c510e63c3a7039044e859bcdfb208aeb81cc7874f7b21f9927ec832742d5e6fd9969a9a8629fb32fb1064d829cc3f96177106a25ef66105e096f0637822c4e7b32fb129eccf8241a1163d9b56c8247287b3091d05cd8796c8e82179b04ad87f1c164e0cc706a185c4ce5b20b12a4ecdb364e3b308a505738795c1b6e0c1f0b0f8a0543bdd4ed9848e85c4c16267d590f038296c184e6ad986a182d0ce5b30cbd167254b6618023411051c83464b9b317a10b205b36611267f593a6cc2d1c3e8e179b052d87f1c164e1ea706a182d0c2e260b1306e98f902feb3091d22ac85e6c154e4b590f938229c14b6165b06138241c70214b598b8982c4c4d827d591bcc8350afab3091d05ba985641ae94d59848e8224c2e267e59058951566123a0a07059382dd41aea17130589985662fba1ebd05ae5f9662d460ca31be05b966123a0893047182b8c784166598f0e82fa47a32337f0f1c87d746129725985868a814113e0c890f0a87c4c913208a506528339c2dce165704ab826dc2fde081f050f8787c2e5a649927cc97e662e4a4b99040753e6695a20d43145c82c9c2f360b4705538e9c415dd4b998f0a878742c4a0d2506d7830bccd326e990b058782c1a1608730539835cc2f960aeb06e58592c6d4a5c1905ce9fa663c7a0d3d0b225ba6610020d09048485cc47e6966998f0e87ecc18e60b730439829cc2ee6084b04e587f2c13d636a505ce8216417b21e3d0b22592663c2a0861381485c9416c2080ea44cc78543c3a1f1339f487a7417fa1ffd058b85c5c3fae0837060f85dfc1a3a089d04ff85cb48a32702934d485c941a4a088f045782d845a6a501927f48793a8a330c890f0a82184434a088f3bf4858941a4a166f04578b4d4d4321fb30b39821cc3ce6160b044592f241a116a198bff970642cfa15eb0bf5821cc1ae63134ae0cc200417b217d90fcc820642d01641985a585d2c10e60a730fd985c2c3c162c34a80cc5ffc4f7217d9045c859f47dd2174aa7f4cb2cc3fbd77e9a5688350c168628b9059385e6c168e68f10fef5cfa610020c8932f482f442fa20a3717d88226c10e6160b0f04597a6c35208613f7485afab3d308010630946a293d30b9b0f2d85e6c12b60cc717085fba61126172d2c748785c1a2e17d70bbb823fc14a669a9112c8350c168664e9367485e6cbcd23bf90f875b3a617360b471ee08d124b1e164e98f0a85c9455d21f0eac74c200419126b6905088784412221fa705738225cd3522fb1044d8326c10e60a7305a58332c93116b69854487854112662690f738355c1b6e161f0f248594c44b269a92cb485c9455d20c0eacb4d25a477f20c0ea4b4c350c16865e690bcd82e6c168e7570af34c3004123a1ebb05038271c1472) (ReplayFast.packedGroup 6 0x6590a7bac32242c2a1e1d0f899964485225c5524c8952443ce674c10f1582cac12d60a9b05ce9aad415d616eb0f4a821cc14e6091b2aa88584c2f267f1106549294282eb1e1d2d3a90a44b8aa74c10bec82e7417d20aeb043999e02b4eb5f450fde82bac2dd61eeb04f598a0410e60a730f3985dcc2c16166b0bb582dac11160a9b05b98342412126ab5291a9ab1280eb080135629e7542d220cd1062887ee4c28a1680a3dad2a943ffd7bb5b2c8879cc1116306131da914d4972163b5863e97e04b0697db5860085d143e8a0da10fac5d6d63d821640aadac7d241b420868a2dac216c110e1ef4acdac7a5444b2092b0595821cc3ce6170b04858b0d2bd6b16150fff8319410ca166d137f59ad6104654b4a35ac78541aca0ca30b425aad62c2a1f130632821942f26166d21ea5f2d63e364cb50bb982c2a996b44f13e285d2d6fe6a5904aa5ac288cc96b1793053182e72f16b0c210f4c562d63e0e6f350443522d615121fc90fc8542d618021ea10450820e2fe6b091d0bbe9ccd2de6b179b042d8209c168e0aa71f008247412860b43045e9ccd615fa0b5ca99ac5cf417396335864487c4caa6a1ffeae9ac32242e161e8b055487e22aa6b08ed06768c2428a6b42912e2a5e4d63dd66f4532c85a4d619121fff040e833b411da1f8913e4832c43d220dc8a71ac582c1096563585ec9ee542fb14635864487ffc16521f29065491d54103952358400832243e261fff059487e242d920931040e85a041a661f710b76560d68aaa6650b41ac24741126170304418b912c06b0c890f899964497224cd50f398212c189627990fa5821cc14e60cd3055c85b2c1b960cc9171a50f5619121fff057587bac10e61e730bb58222cd0ca081cbceac32242c2a0aeb0f75821cc3ce6092b04458e702fdab0a89044987ffc3bda1629041982db2cdab31c10b8451b5615d61eeb04f5821cc3ce617730b058222c16e62c34be6ac7e24b9ab086506368372299ab0c890b0a87c4ccb2269510f3985e4c11160b2b0b729d242a1ab091d05cd8796c2f36095b0fe38331c16ba08fd0b8182d0a8eab0c890b0a87c4c3ffe0bed0636821b460f21f88a1aac8bc42c297d558644858543e2617930b36824cc13921e94a2aac32242c2a1f130fff8212c18960a4b0b25821cc14e61e7306b98226c3cd60b2b047585c6c2c260a130be185e4c3c660933040e87a541392166cae2ac32242c2a1f130fff8212c1496164b2c20821cc3ce60d733c60835ac1656171b06498584ca0a24f958b6982b4c3d2a081d065485bb2f72b44c5040056e5615ae4994b5cac58543c3a17c506848582c1a16087306b982bac2c9609ab37a285f6417b21fb50bda87b7487c94995840087874f52a17550faa87a7c173e1f9f274ac2ed42d560873044d8bec460a97a95863b9b252b52b1fff1c128212c149608730f3985c2c113608eb35525b256197e4ba4a64ad92541911749584399bc52a92b092d20e2592562e160c6b284a87e22b12b0d31244a5a25614b61f26a44ad44e41a1170958b64859b2a12b1fff05b8935c2812b1fff063682cc42d196f158400827cc2c161ed10f10824228e2b171331ec82c4ab62b16150fff85f14c5ca4fe5330a85874143a2bd13c8a9f79410e6084b35f28c7cc596979158400921942d022cb511a8821cc3c160d0b0575829cc1ae66f4504558592cacc966158b0a82c543e2a2fb13b488226c153608730f3985aac3dd66be4ae0ac7ffc3f6616730439879cc2ed60a9b0b0e9b99414396815844d823ace02b161d050e832243e261fff0476833b472a14fe58fd982dcc10e61773042585aac13d66be58f0e9bd14918a0bd90bda90f963e7a0b9cbef2c2004191216150f8987ffc2e160aeb044d9bd145f62161d050e9bb943f120a6d04e485e4c1a666ae4b772c2004191216150f8985a24195232550f699ab963d2a769105959c6942fb162e5840085dac11d608730f3987ecc15d60a4b0f559bd143f6a55650bec823042d0170e584009069496ca4c252ad285dac11d60ceb0439879cc1ae61fb30f5582fccdb8a1680a5b2d459410017365864487ecc2ce608730f39827cc111609d115c887b42aacb0801052587aac17b21f210bda5a5963c2a092d0b1290712a2cb61250b40859ccee825e658f398fbe2dccb0c890f898d1843ffd56658400832242c2a1e1d0f8987ffc3f6a17b50f9a87c8417b209d9064a87b74143a161d05ce87bac3ce60835054d8d182d0cb0aed0fc45219610021e1d0b858222c10e61e73042585aac2ce61eeb0b409bd143f6a17b50f9a87c84a7894ba5b4d287ecc2ce608730f3985dac153655a53ba085cfc5f6155a5864487c4c3ffe16ad0f5687fb2d34b71250b9f90692e34b08c10f3987aac3f6941a58fff9ca94984a6f45057587bac10e61e730bb58222c15366aa597d892a965186161cb952c200419121f130fff9c2942d5a1ead0ff6823ac19d61e7306b987aac17e61fb505a082742e14b08010b0a87874864a0c952fa08c15413e61df335a285ed410e61e7305ea8230415d60a4b05ce87cf413b1432584009d494d68a0b41046089012ea4b08010b0a82744be820d41058a87c54ed2217d8b892c20049c4a1680b092d9894878a087305758226cbf894e25a412930942e7e6625864487ffcde8a0aeb0f758dd9410e61e7304f985dac153609d117d88b3d2984b0c890f8987ffc2d5a1ead05bf87fb4a5026f44a412d0f1410e60aeb044d834fc2e7e5fc58400878745f625f41182a877ccd68a17b50f3987c843e6a0a4b29e2c2e743dba09d8a1e2c200413e616ab36e2c7b441a4217b4bae2c2004938a168130a282a442e96238104e85271617320c510f688e6e410f141c5a5689e5e41a865b451d3853b16115a7744bb62c34b4b98a0aa72da885e6c19c62890b562c58543ffe09b32fa287a546b320aeabe62cf614140d5cc586969e5e4474239e933a0553163cb6310126825131612120d09059085d042d0148c58f0e8212c2d5617d90f6e87ed2fe8b0c510b4057d1672d21e1cb7a2db5143c39))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f15064a82a545f622259044d87a6c10e617730b0591b7619167add84849a1741a116add8b0a87d9481ba160b0f058242c10e60a730f39879ac165608eb2f5a87a5289bb1fff04f982fcc10e60d730b858226c19d67014a06ec5854138a08f104845bd76bbda095ea7aec7ffc145a0d5eabaec30b43ffd675d961c85c4c16260ce30fb190d7443e223a1149087aea86bb089305a385d1c3e8e179b042d8296c3d761fc70be387a9c740208d306e9892a2a2bb7fed23f6585763f320b9904f25f97617721e38af2ec7874be8a2d25337a8284c17b2465d8b6e94cd2f4bb16150f0e85ffc1032631d0f6c897e41b320b9d046e85c14160a09150bd287e94108a325506c18e3fad0bb08010644913c4e0a21f88b02ec7ffc2c16090b0439879cc2e166814bbcec20042c2a43ed3b4888964d33a08730b058272c1256629d0f4a85cc45f621681064d87e6414e61ed91f8a87f2c140a4f44b4cec20042c2a17cb044d8bec4fdea1e95069582cac14e61e7306e58242cc53a1731060485a043f321ed9050282912c53b0801050485dc42d0208190f6c87e143c09549d8400878742e161f0b0445821cc14e61e730b058212c13961fcb0b3987b2cc63a25a52c408cdfc1a7a1e3d040c85a042ee20a09050282512c63b1e1d0bec82f64b8320c192cf653476191216150f8987d941b323d1921f682f642f4a1fa50425821cc2e161e4b046585f2c11361f890b1c85e4c1ae20c790b1983512d43b62012c4085fa42db2163d244050876150a0871054c570765ed23e20b60ec585417d20ba531008248c2e09441db6f685852f03b080104e887b4415227f44b80ec24742e260b130b518e502ffdb0ddb0bed85e6c12b60b4705538329c474147ed94e487c2413e228a116d088e82e7db0c010f6082b04137143edbb4888964b8315ded851687ffadbdb09f305f9821cc1ae6089b0b958ffa2f3db16e33eda567b616e608590bb9827ac173951ed84e085902c3db175d05ce507b610020c890fd985c2c9cf14eed8b8982c4c137a35f0b376c2a3c11c20adebd76c3004123a636d0bcd82d1c6c923e990b938229c10b6165b06c38371c17760a391d8882f742c8216830fe0824d44f8150ed860088b046c9231a91f4c8590c2e4e08a72f468216c2cb61e35055185b1c17760c3d1d888fec2c6db0b2729c68228c2e255d6dbf0683544ea9a756d85448585411261fff0f3485be416c2532d2b5682ab4135a0bad0bd68785c1bae17770bf78267c2efe08ff3236971b42ebe1ff52dca82f3418fe7acd236682d0ab8db17df05418b2cc186a45b50413591b62c9e75ad0baf85f7c18020c3539d685e6c168e7bad04138216c15b6088706c3827d43f1a0ac1245a5eeb616860d4331988d1247b8173ad86008281c3e0e09871823827d43f1a0dc10b205d6b62c2a1fff0ffa96e54179a0c7f3d6682d0c1a861e0338e685e6c164e17130f5187cbc1b8a52acab56d3634915a09b53f468229415ce0c1f0b0f95632a55b16153c9a82e9417d21e730ef98252c3e960b2b054d87b44612a2fb11be4878e2915b40ad11c4833bc838a1e5ea056dfa3415121e49067792cb42f360b473ab891cb6144e165b0b9d87fec75614b2d869d877ec7561532db6169b4b4c69a41c5366c8797ada5b1fff0ffa9363410020c890fff908b43e0208810b088784415ce0b17044b858043d1216d12ba292b442be61e6705a1829cc3c061ff30ba58ca042d620a2d35ca508b63ffe1eef051696e52d85b1615044987ffc155a1f530f0b8375c2eee17ef04cf85dfc11fe0953296685d7c3fea70e505e6831fcf59a0b4306a18780c8d9a164f38e685e6c164e1713058987a8c2dc61f2f05378371417d23d193c9a879cc12961f4b0f1c8c252e39b091d0fc382d1c7c421727042d8361cd59a091d04ee8377442b146cd854185f7af59b1fc73d068309ad59b0b5d065e82af4715152cd860087854123a69a906a19b3a42f360a0705939156416ea0d750b8982c4c2e8e08c7049a82af43d46085b0b2d8590413f617c7069387dec2f420ba1055a8210c2fc61ff906f282d12c69b0a89044985a943d4a1e4906a997232ea9b0a890b0a8224c3ffe418d0556826b42f5a1e1706eb85fbc133e177f047f8294c12a61f0f0f349493410c24a8d05a18350cfb1a17610baf549363ffe544d31868bac42ebe0a2d0ffa8c5447365544d8b0a87ffc2c9e0af90bef981345d625d8d0ffa85d7ac09b0c01254682d0c1a8617032f4682d1c2f361ebb0f8382c9c1472213905e0834d413e9538d848e87aec138e3a58bec6dc834bcd15d8d97589ea342ebd4d8d8f2b9071411ad558d8fff9fa343ede1fef067787fd4145a718d98a88f2caa31b0c0f20e28783a831b09ef3f46d07143dbd5e8d848e8f70416ba08a70b5e8596c17760c38bd46c7ffc145a33791d7f52a363f8e0c270bcd8296c168e09273286572361802091d06779cc34eae20d4305a385d1c2f36085b050382c9c13f60d2705ba835d416260935055e85904156a17a105d091832f61b0a8306c88dbcad61b1ecb05e58b662e61b4ad13d44833bac61b2c390b8982c4cc21a0b470bcd87f1c78720d42b286c24741b761f27061c82c4c7c42226904de85f8ac21b63d91378887c2fc1b0b9b0f2d85e6c12b61fc705938331c70d1460d85a285f8af41b179b052d82d1c3e4e3e20b906c5e6cd9d1520d8b0a82c543e2a2fb1112c8226c3d3608730bb98582c881b0c8b161a5e0363fea70e4ac06c3004123a0cd5056a858bc2cea1ea304838e0a42e256ff58f0a82474112616c306e1821743d5e7df50b8997bd43cca1727054c8216c11757df5848e8224c2d861eaf130f8c0a42e2565f5848e8224c1006167f0f378290c2dc60c27344a82c4a83eb1ff52d8a5fbd6b36a1614af7ac7a8c2e2630290f425dbd63c2a1f25276259bd63dd60b1b2fa28584ab5eb0c5b160a8e55295eb0c01048e8335415aa1e74a17ac7c4c3ffe1fb30b39821cc3ce6092b0b3585dac12360a9b0b098284c2f860c230bc99f5543c66081cafbac7bacbe8a) (ReplayFast.packedGroup 6 0x9290b1085942a6c71fff041691a4286c71fff0be69eb72bac70939213187ae45f320aeb05c8837a410e616990bae8cdfa92c7084b06258292c2c9655810439829cc3ce60d730fd985c2c1ad61e6b04758342cbd6a0d090484948d4ed216263afa29418a84c71e1d0fe38209c2f36085b0bdd822ec12722f990f5c837a4172225f930f685a62a0c71e1d0f898d8d48daa0a130b098288c10460b9d0b9e8298c4baa1792add1c5a44da456ba3840087dac11d62e0915f2829cc3ce649bd0ff98242c8bb975a38b0a833e4d84565a3ba5182f628b471e1d0f899f2d42c260a1304b18598c173a17c30bc98226c15361e9b0439879cc2ee6160b0b3991b72b5471e1d056e9a514fcba1ed8a951c24b416bd62a38bfa831dcb9457ca396388257ab94720553e815b28e40aa600333015d28e3c3a1613232e8284a89470b591a085e28e3c2a1f2522015a28e3ffe1ff5227e5c28e1002168104c882e64cc457f238bea98802be471e1d0f8987ecc2ce60b730439879cc2ee6091b054d827acbe8a161305098308c3f8664b4ae91c308c17396d238b0a87ffc16625cd4aa91c32242c2a1fff054887cc41a12160b0f058242c10e60a730f3985c2c2d161df3066882944f9a966238f6c821e42e720b39220e8334294470a9129005c88ed43a1e1ca911c8134fa0562238b9f832fc15ae084f3611d8ed482e94c238600824742c823f99285a5108e18020a890b0a87ffc85860d110f8885b9c122e1717064b826043f0250830b3485f34186a74c30b0b8f9242cea0cb504309870c2cce17c532e18a1148b860a83067c8259acb8776c30f0a5170e3c2a549514228349415061f672f618259ac3871e150efc85c94a9295ec38f0a833648d8676c3862a82fe493060c10a361ca114d2ca5b510b818239c748a3d19312182d9a858744c310a45f30e3c2a15f9054188dfc4c2d74c38f0a9f31418aa6d02a261c58543c2a1fff37c19f314a98a76c50b6287e542e4a162506929550cc686095705eb85e5c3f2e48830b34833e47c9208612e2158d0eea8608611b888fee43dde0d3f2e215d50ec9060c00aaa1c300415062cb311bf87f1c104e0c270bba85e6c10b60a5b0b4387e1c168e0a7b044387d6c559273ed177c8210491060c11061a8364450896243b3a08350c3f066bbcae21c7ffc185a16d70f1f832fcad060c3518238f9242cea6043065a96d42a087549d19c85810e5d8a170310ca97e0e748a0d42b7c1c30043c2a177906ca8215418aa0bf90efc87be42bf240833a818dc44b1060c3518238f9242cea0861065a9260c18220d810f77834fca30549838bad9cc0c11b551838600859043d8216c126418b994950630052b41c243c2e7e0ccf0427834bc7a32086ea541c5b8c16260b270bcd82aec8ca22734ae41c5a743d3a5902a641c9b94e03a1ea32c5e5920e1aea0b75055a8e3c2b1071fff0616878fa91071fff061687b5aa1071fff06168285a81070b9b062d8796c6162179b052d8256c44c26502a381d87f491fa4a032701879ccec0573038bcd8596c168e08a71f105f40e62a2600328015b40e140e3b791b245d40e140e3b7914645940e3ffe575d0be687afab20771030f0a5a40ee4b27e4523025c40e3df215f90f0e87c4c17fa17fd0ffe9dbf29c07088b3fbe5d80e2c2a1fc52f2e5980e157e0a77064f82cfc102e5202a501c246ca1fa0b1aa901d080c2dae4c02a101c5854a00617c504875b00e2f8a5002a601d500c2d8a5002aa01c27bcfff96403840685bba880776f5045690f62b007080d061f5a00e2e5a5d6ca401c2d0c5cf21df4a801cc3944c4960038b05943f412157ffd863b947f4dffb08010f6f82034a98a2eb132fe8213cfbfa30e504e899bf41522170b3a4a85a02fbfb161505e2827141a5e086f1baa9d2d2cbfb2cb30fe38309c2f360a5b05a3836ec780d51fd9e598257ac3fb0aeb0f75821cc3ce6176b044591ed2edfb1e4f317e8273acdfb0c8904e88ce4410021ed104e88214415221680b17ec5854e6ca781d04f9857cc10e60a73157f85d2c4a9144fd8400878742eaa1f55274a523f610960a4b287ec21cc3ce6170b3fbec23ac8f695f7d859694572defb0a392ae8830e2eefb1e150f8985de43bf21ef90afc9f5f417260b770f4f82dfce1ca170ebebedd5f42ede0b9f18a8922f2eafb657d04db9a1f2cafb16150f0e87c4c9cfa1ffd06c98f2cc3c9e09cf04479cd94162a1f153ae2539f63dde5b15365e559f67d660a84b33ec224c125a3ac0bd3ec34fcb8f95a7d8fff85874143a086d063698cd2c4fb088b047582a6cb3b95c7d844f9d1f2d8fb1673108097052e8fb1eef323e551f611626dbcb23edb8f43fc65abd243e90af2d0fb08f738c6521f619b2718d0b0a878742ffe1e9d068e822741b7e77bd9e5983254152a204d1c26942143cf96bbd844982d1c3e8e179b052d87f1c3d4e218105a15b6f61a124dbd8fff8582c121608730f398226c11d62fb1173e526f63ffe170b0645821cc2ee6176b0f4d8bec414394ebd854485ea4135209ccb35ec7aec5ee20dbabd5ecd0542c295abd858690af419b2718d0f0e83474b87942bd8b0a9b2f42df25b94b65ec58549a7a74bd854a8f2caa97b08930fc382a9c6bf208d2ac5ec5c9c40520d84a45ec20043c3a17550faa85dbc68ea0bb4af9ec24f417396f3d8b0a833e43db1773d8bb0823baae7b0c3905ae91cf676f21ebabd9ec246c16361f1b0439879cc2ee6170b047582c2ce27a23512c9e534f62c1e0a8f044785c3c141e0b973d46564f62c2a1fff209e82872e27b16150fff85874827b55a504d9834dc5a296e3d968a8f2ca9c7b172d10d28c2c4d9b2080d3d76943b2b47b16150fff85acc3d660b150f8a83254883a7678ae1ec20042c2a1e1d0bff8f2cc192a0a9518a8881343d3a089d35ee8e132a07b08010b0a878742ffe0d9d044b8327415be3cb3064a82a54709a204d35eec79f42bd61deb05f585fac10e60a730f39835cc2e161ff30ef98342c8bbb3633152185a02b3bb70150fff5a7763fea1ffea4eec5854162a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c030b0a5a72e4dca701ca4e5c247416ba683505a38d38414857ecb8644858543ffe44e30ffa87f3413a21ed10b4887e2411521f291ae483072a597080d0f8f58b2e101a54c4a165c58543ffe1eb3058a87c54d20574cb840087874a196179905cc85b64b10216810fae9b412a1970801331187b6418a23548afa5c2d1c154e4d58a7a5c5854162a2fb13b488226c1536169b199a85f6410e61e7306b996204169609cb0f658352c6d4a66590bfc5952e2bf2084ea2a5cd394bef9794b844982e6c18b6179b052d87f1c3d4e3484a0a5c5fc4113e5e4b865f9692adc97161506a78cfe4174a337f2c4a821cc99295a4ba2899092c54094a4b9f1089914ccf9524b8fff828b483e9424b8f0a87ffc83e6095506ca8315417f21ef90afc9412c2fea7ca304da828b4eef9504b8600824743ffe649304da9cfccbb167e8b066a82b542cbe178f04679874c7a320dcd0be685ebc2cea59130b4f5762e191216150bde87bf43f9e174f25c893474174a0be932c89da443ce60ae504459bd8afd17091d044987ffca5165f0b0601857fc129e0dcf1e8c947cc1b9a17cd32fa54a2e123a08930fff85b0c3d860dc3062e82ffc169e17cf04898f464a3e60b2706b785f342f36097f055d87becf3d95f0bbb858ed24a3e6174ebb85d9c2ca3e6084eb385c300415121fff06e6830b42f9a550b05a485d2413021f8128418585cea0665c314385542eb21609bf0f5f877bcc215590b85449042c12920d4904eb9842e9ba61edea085c300415120893340587a943e9e0b8f05f78f464175e16e3058982c9c114e179b0b2d82e6c15761efb05a38241cf3da17451594832d4154251ed0b3a5a02e3dbe0c35216182a24112609ad05d685eb418fe1ecf0b27904cc7a32090705378596c2dc608a705895cfce1802091d0fff85ba413d21df70f9b832dc3dfa3d1928f987adc1b9a17cd1af485d14512a0b12a8f9cb4d4c8324232a0f9c27bcf9e57ef38600824742f3a17030551943541686082706139a6a410b60a5b0b638781c187a30473ada5f3ce3c2a091d044997ecc14ba165d0f2e8200c18060a030b0185d4c3e2e0c370fce8314c2bfe17b32039826d43dfa16430fe38209c184e179b042d8296c173608870f238789c3c0e1f273d7187ffc107e517306e6830b42f9a0bbf1ac2859fc186a28f8a8b9c200418021e15169a990648466094f2d7187e54d0e6172d069682efc7efe7ed50b3f822c413aa16352401961141a12164104488782c2c420a730b4087dcceba56873860085c4c10c60c35182389de280e71fff3c498237abf671e15048e8224c3ffe613304ae835742d861ec304e182d4c152e093705ff85eccdb6678930b6f5b6ce136a1efd3b99837342e5a0d2d236a8b4d4c8321fbf04bf908cc116258453aa282d3c1a12160b0f05821cc14e616f3060d8372c10021e152c9987f1c104e0c27051f85e6c10b60a5b054182e6c3fb60a7b0f938244c3f2a16252131835bc1b727a5d298985a0413721f9916a45dcce18021fff0f0985c9c3e4e08a7042d8296c2cb609db06c38309c120e5933061687efc147e0c351f248e4e42d820c4cac99cb4d4c832423305a78b2cc147d6133859f918ca82670c011f248c11c4ba216c1056087e34741609f4a319c7854d4665a338bd985afad4675233324987bf42d7d52338b5f829dcbba542338b0a87874174a0be9199a9fbd4f06617d9342996202f0670c890b0a9de74a93a08e50fc4834c4a7a61ed904258312c1496164b0439829cc3ce60d730b658372c16560d0b143254f4e170a0c450f028ee9414115dd3840b85b5caba54dd384069130aeba7081906605574e1802091d32a98335415aa1ed50bc082904bda61f1eb0e9c5854174a0be9386957b4e2c2a1fff3aa982034a6a6178f05d282fa4e1a60dcd061685f342cea0a9f0b4f8281c2c0e1e070bcd8216c14b609db06c38309c72720d430451952f2e1a71e1d236a8b4d4c83237353f7a8ffd42fb208dd2d518792c129608730f398582c2ce66e99358654d4e5ae62cb306138296c3eb61e07060892bd2eaa71fff3c4982c7acaa760530f6f9924c136a080d28a983734884551538644858543c2a1e1d236a8b4d4c83274530427878fc174a0be91b9a85cb4838a7ef50bec82e742c4a1f5d04378ca0411ca5042ba29c22c41a121e0b05398372cd83a084eb429c2374d61a5aa30f398252ac0a70d392c4996bd4c92609b5214987b7c85c60a83165987f1c104e179b042d85eec154e08bb053d87ffc3c7e0c2d04589560457ca43133651834242c161e0b0485821cc14e61e730b7985c2c3d1616cb06e58206c13361df338499758c1b7253133e61826e42c6a0a350b4c50a4e2e5a1edf2e49c3004750a0c3518238f2ecf98564938fff8257cf1270a2d22715624e3ffe62a305169f28ae1270c890f0a87c4c112617ff06d282d94fdea08d3231a8969414661f890681897c42f261e2321aa54c4e18025763054450c4e11360a9b0f4d821cc3ce617730b05859cc881945138fff858b49fc559138b718241c70520b12b889c2664177951138f0a87a8c1a4a1712bf09c29941b915e138f0a85c94434a4e3d161c97072cc272c391d0091cf47d315a1386098237414254a138f0e82bacbe7a0dab0b068c102f8270b612bf15704e3c3a1f130b318258c2f2617c305ce5104e8b460aeb0f75827ac10e61e730bb98582c11160b7321b157f8e3c3a66b50f8953f8e8daa6262bbf1c242c86c557e38400832242c2a0bd1051b834dc1a1216f924f154f8e123a1f7d0b7e82d72fbc71f130fff858746a220a1cbaf1cf804154e1ea70bcd8296c3d761f472f025278e2c160d0b05858a71c10e60d730bb982bac2c961f1b2fa29968acdc71fff2371c7fd412bd7ae38406820fab5c70c01045d829ec3d7216b905e085a6285c71fdb041d830ec2f360a5b04ad87f1c3e8e4f40a271de0343ffd78e386448585480ea0915043287e2414a20cd105489c28abec74555229a5bd8ec06a1f88a7b1deed4c76a4f74abb1c22442f220b91066887d242c82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0f0b3382fdcb07608613aa15501e2c2a1e150fff91bec121e1725257d8335cfaf609df2c6d98fec2fea1f8f061682be4d67659e9347551fee3c2a0a110fd38299c3bf258db040682f9ac7f7633b175899d72fbf726e52c9d577ee3c2a5efb0bbc831542bf21df93a8182fdc2f2e1e0f0b33994ec101a086115648c004ea855efb8f0a91beccdf61797357d8335acdf772fb3c7d51bee3c2a16670bf39abee2e4a4afb84069db12e5f742fb0f078b1c4b1b542fb840682a0c1a8678a32c6d82fdc7f724cf9043098b6af1f71e150b2187f1c104e0c270bcd8216c14b60b9b068385a1c3f0e0b4705538221c3c0e1f2711d085c943c1e166704068aaa42eea2ef8bebdc783c2fce5e12b6bdc2034186a17032fc1555ee9b766f5d3cbd515eeeb360b8ebcbdd89ece2f6176104af525ee5f6259dcb8bddb9ec13ce0b570fcf8347cd3ba48bab73dc257c15ae1e1d0f89929ec2d261e93058e9a774a0794a7b8ff387ffc3fea753ab13dc33642e7e1eef2c3d8219c132e0bb70b0a87ffc3fea16f935dd561eecdc6095f0b0a85be43ec24fbb04f382d5c3d3e1f9f345153eee191267bb06c496e52cf777bbb044b9b252f7771fe72dddc7d84e6756bbb8b9b87d84932973bb8f5d836ec2f360a5b05a38efc2bb77098f1cd88363a9b770d3f3371878743e261fff255d826741b3a1e93044b828dc163a0c9d056f87f342c2a46bb054799bb4e97a5b94a35dc33642ec216150bff9def295771fff061682b5cd9760b170faf85d84f4f96cbb8ff3992ec11de773d3d3e592eed67648bb0bb08347c176e59e8a45dde9f412bd70bb8f5d836ec1776179b052d8596c168e0c27045391c52ae770dbb0f938d04414724eed048e5acee2ce65e65363e5ccee2c2a16f9227158cee17363d611a829e52c2f36176314485d4ee3ffe0a2d3d3e594ee136a763b16388a812b277613b2f8287aec1776179b2d1d584ee17360c5b0bcd8296c164e1ea726ac5d8ee8c7616beab1dc5854192a42caa31dcbfa4c8762a04ad1dce0a4be956a3bb681881c294770c010f5d8281c8ab20a39061c82dd41aea0cc7061085e847721643b8f0a85ecc14ee583b864f87cfc8075483b8600835d416ea52d93c5a500ee157e16150bf898b6c2d8a0bc504e282cfc2dae08170f0a8b9c4121e4adb29edc2a2411260aa50b5287a94145e0baf2ced8bac43fc20b9b0bcd92cb2b3b7091d24f48dd5473624e851708836ec1686179b052d87bec167617fb182c8eac416ba09dd05ee959f295b71edf31658bac4fbf962db859f90b6e2dae5cdabe6dc5cb489515cdb8f0a9916c13de4a5b040b8b9c4a1b6090f2c6dc78542e4a6cd921ec8bac2a1b70d2d0b969728c3c7e2be5049f93d6e100216150f8987ffcb08a75452095976141402552305488582c3c16090b0668821cc14e61e730b7985c2c3d16089b0b4582cac2ca26935231a821b43d2a179305d2828cc121e1e150b9287b7cc5966bbd17589d2d41a5d4a5b86e69108c2fce1e152e2d877e43c1d5c5b8f07878542e4a6cd920418bac2c8b716150fff85acc3d660b150f8a8bec4883a2259044d87a6c10e617730b058322c86c67b9b0bf69d9e2f7371e15399590b2cf57a0c550efc8343c181e166705878fa44da06416abacdc33642fe209ef34cd8a814b4661e14b4cdc5afc3c2a469b0b6283494a49617ff274d99a6c155d4e9b8b0a82e94f1d65e4ab34ddb3ac1a5d469b859f85b5c815670eb294d8a812e5370c052f2554a6e2c2a091d044987ffcde366a1b04018300c2f8a524b06169b3ac80e60bbf065787bf4a2261f27052d8309cf5c60a42b78dc300415121615048e8224c3ffe095d06ae85b0c3d8609c3054b8344c2f8a524b061685f34d9d60b270b9385b7c3f7e097f0f5785e6c10b61efd05cd87f6c3f0e0d873d0d821c43f6216410fa482ad43be216ccbd0dc3134126a6ff4b50dc24743ffe0d5126f585ef43dfa0d7d047e95d749eba58eb1414996443ce61df3044582cac12d608eb054d8bec4fd960b1f0be69b3ac16ba0b5f0f1782d1c3e8e08c70f5185e6c14b6165b0f9d823ec164e1ea70fbd932ac1a254deb8600858543ffe46eb05c0831042f8a524b06169b3ac2f6e1e770b5b9444c114e165b046d8241c18223e49043b51bae3ffe6aeb05168257ad5d71fff04da8a0a4185a64eb054f9b3aca596580cb675c5854180a0ba53c759092ac9d72c71221187b7af1d70be927a5563aea49617b6b475c5fd4b47a62a2b875c58542f8a524b2fb59483488555f6ba8f98205c3e7e5ca30bfa9258c14ee095f150287bf4157e536ab9b5d22ac7c91536bb6359603461626d0320b5834bc3d465113059385c9c2f36085b0b4382d1c1b0e0d0d2c78922ac3dbd416b848e9292c164e17270bcd8216c1a0e0b4704438f3c4c4d60b5d065a859d4186a1edeb135c78d43dbe17750b818a3e2d8d70c01048e9deac19aa0ad50b1782a7c2cea2be52615904ac140e09070b4f85e6c2cb60aa704538ffe2ef570d2f0f1f8af949856412b25d59a72c127d4bab8f0a82c9c2e4e1f27045385e6c10b60a5b0b2d82e6c1a0e16870fc382d1c3d8e0aa704438309c120e22710f7c824fc3dbe091d04498ab242eea0ccf177c92e44e44608830b818f6043fd208d305ae9bcf42ec60cb53889532ae3c2a08930b7187d8c100a08d306b2908748d6948ab8600830d4608e27c50626502ae1b9a4b2b14149492ce6565e4b0f17834b42e5a5ca30b9798cac165d4b2b86029f4aae6577abd24ee994aac6572be52615904aafa57161522719972c2f8a442b3c95554ae2e5a1e3eb295d50aca5460d5ebc95d924c1a5a172d0f1f8af949856093f2095c200419121fff2c22976142d02160b0f0587dc410e60a730b8587a2c1136168b2dd187e248c6a0ced0428974d2985717e93f919288aa8570d2d0b9687afa885716150bff87ffc3d660b150f8a9eaf45f6222593b488226c1936169b0439829cc1ae617f30b058362c16961feb271a8332c1a960d0904849d32c3c72614534a28240c4a4965cbad1e88154c006) (ReplayFast.packedGroup 6 0x9c505e2920dc3dbe72972a6285b5cd16e653b3e1b5a2de121e65fd1758918ecbb7560b7aac08af94b08a5a7d2ec28582c3c16090b0439829cc3ce6170b0f45858ac1136168b05c5830ac165640373a9b85b5cb06d75378644858543ffe0cd9394d98cacbc6e16890676918d4103a1e95043685992bc6f0c890b0a87c4c3ffe1f89063682cc4cdae08ed0bc9829943d2a0dc9064896a1c83d97c37860082a243c2a0d110b8885f9c12ce1f670afc959e2b06f4837040b9c0da906f463b220b5c0de121e1e150b9297f5a806f08d10ba89865abfaf1edf2a62997f49eb6084eabebc7b9c1aae1f6f060f8587ce7ae640336eb5cf5e2c2a1e150b6285c94181e16f936335b75e2c2a1e1524eb8303c2df2457b0afc85bbc8e5a2cb2a4ebc58543c2a0cd90efc92cb4beae179b05cd8bac4f62e0af9216d59b5e3ffe49dd040e85dac11d608730f3987ecc2e1677e2a16bc7ffc10c27c970bfa9dd5c3dce0d570fb78307c17de17cd3773878542e4a1df936f385cb4af2e1deeafabc5854138a0bc529ed5dd5e18020a890f0a9595cbf2e0c310b1885d5c106e1e3706248275c75520b510fa882d84b3d217970fd9831cc2ce617250efc821cc14e61e733e6d82a2c2ed6098b044582a6cc32e1ed6ab2bc7ffc1bce1717064b8585c2f9a1e1505a887d4416c259e90b3387ecc18e616730b92877e410e60a730f399b3641516176b04c58222c1536172d30cb8285abf2f779705b0954ac942d7797abae91e5aaf2f0b510fa89ce5a8f2f093f05a887d44113e173f39cbc78743e2659e90fd9831cc2ce608730539879cc1516176b04c58222c153661970fa18230c19866c96b0cbc32242c2a1f130fff8bec4d52e081d0676823b43f12179305989f84ad52f0c89314b87ffae52f1ebb1dbc99af2c52f0c6d100691d52f92f089f065f9745ad92f0c890f0a82d84b3d20a8f0fd9831cc2ce617250efc821cc14e61e730fd5829ac111650950fc4902542f7e172d2c01975b2f62f1e150f738355c181e16ef05c785c94101a49e932fe5745eca2e0b0d3281967a42e7e6b3ab28bc2d84b3d21fb30b39821cc3ce6176b044582a6c58e2561706e685cb4ca560dbf24bd5585e3c2a4a1706ab8303c2e4a1df9320b5285e3c2a5c17062a85c941a1e66870f075705e3c2a6cd90efc8343cd4761e0eb20bc7b9cbbcd4417977487852f02f0a890f0a8224c3c9a0d2d243382294154a09a5057387b9c3cae0d5706db87dbc3fde0c1f0b0f8594c9dce08613f7382d84181e1df92ef3d900cdbcf091d385d90f64f6ce0a390b938229c5872085b0b2d822ec120e483b041e82dd2fdcf1e150b929bb9e16c20c0ea773c58543c2a091d35b387c94c1ce1779047c85be415f21f4f060782e3c10223a01161c87aec13760b130bcd8216c19c60b47053d82d743e0609190b5c5839ebece0b8f22bd994eabecf1e150afc9900c87b223890b7791d9e99f22cb2bdb3d28ec76f24ed8b5b3c78548cce0c0f0b92877e4e2ce49673f3392cb42f360b9b05a38bac4ae760a5b059d85fec75614967b29d82e3ae2cf161520b382be4171d4167ac339f99e141a1fe1251d9c2ec87b2179b05a38f01a8ccf1615066c85f142df21e1522bd857e4d8ce586705069ec342ddd6c678b0a878542c4a0d2505d7828bcdb0e5a4aac33c92cc596616eea433c7854950e0cd9221385de43caa0c550afc87be4ea0658a70bfa9aa9c10c21eef056b85fc49b4e0c77069f8227c197e173f234d8213a9b4f0801064485854142216110f08824441602098906b3833442f8a09f30ef982f9c10e61e7326e98302c1196090b04848d20415e16aa786ba82dd43dbe0cb5051a8ab24168e17470bcd8216c164e17c7058987d8c108649caac53c205cee4e0dd10fd38365c12ae175705eb820dc3c6e0b613d435dc9e10020c890b0a9152c3dde0b61056b9c49c2c221e11048882c0413120d6704e885f1413e6087306058232c69020af118749374c17cd7127a51382ddc3d3e0bdf0b678293c101a44232ad285dac19d6087306b987ecc17e6781ca513c58543c3a17c52e419709c15ee7826ae13c227c197e469b0fc78203488465222a213c31dcd04d7827ad4a9374c3f6d6827844f878548d0e16c50b1287c941a4a0ad705b087bbc1a7e54c70bfa87f9c2c2a1e1d0f8998b1cf98a62cb22119a71c3e860ac3054985abc8b0e17bf0458922542df21f1520a55a71e102e16150f0e9ab1c106e0d1d044e822bc2cde7543169a85be4d43245190fd9920141b7d6ac78b0a85be4ac766a33069758b1e3ffe0c3f0fef824bc412a61330bf694832a98f1fff27239951cc18e0c3f0fef8277c125e0c2d2a3e5831e2c2a1e1d0f8982034884653470fa182b0c2d5e17bf045883424912a16f90f8a9800aa68f16150f0e85be4970e0d1d044e822bc2cde204d37ec5951e10020c890b0a87ffc2c221767060b830b411620d090485879cc2df22a54a723c20041912161522c39a11c142216110f0887e9c2ece0be7056885be4101a62cb061a857cccd0e5c931762829cc3cce1e0318a45a11ea08e171725c385f9aa08f1e1d3dc3820dc1a3a089d0fef82034c596442335c391464cd0d7b878b0a85be4a70d6b87ae498fee2970f16150b7c9d61aa70f16153ac3824bc3f5e613336c3c2c543e2a779cbac3c20348846563b2e515161e192e1e37061f82034f98a62cb061a9fbccb926668718238bb146b8a300510ca9b5eacd0f7cc51f2451a1e95f61edebd43dd66c3f2d5a87b0ae88092d50f0b0d3ab652a1e3c2a58872143877e4990d428785cb82a3c141e170f3b835321e3c2a1725257d830fc2e3e08d730435621e3c2a17370b92877e495f61fb6b043c7854f60e77070b92877e495f66706bb83c203c111e5306b383c7f7c15de5306bd83c78542e1e17250efc92bec17bd53078b0a9d81c2d8a08953a819a41c95f617e70b0a8783c19ae7dfb05e2824bad20f1e150afc877e414ce0bf7329d8b99410c226e515648783aec0f1e1523fd977eca80e1779062a857e43bf20c433a818f5842f2e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a9f8f3a94b64eb9d6a9f859f9727a953f1e15048e836f4157a34110b2a8350ab93f1fff304f8205c893e090f237193f3a893f09b50487857f4a13e16d7258f878faa13f16d725675827edade5f1f2ddd8257abe3f09b524278205c3c7e0c350b0a85be416c20d2f39379888a963f0c353a77833648c5e15fd1d42879d47c923071059a85cb4b23e16bea28fc7aec56f27296ac8fc7854127e5bef22099f2d48c3e561f0bae85c0ca9de0d2f0f129363aac3f091d210f82d728c3f1e15051e85ad48f5e596f34c7828941ac6086ea10fc7854123a0b470ba387d1c2f36085b052d87cec3d761fc7060387a9c7c02624316598350c199e3339042782af4d5ba1eb50437828946eaa6faeadf7c78543c3a091d2cf487d443f660c730b39825cc16e608730539879cc1ae617730545829ac11160a9b0bd5827ac2c1a5aef06b18258c10de0b9d051285d74b2de09590b5a95cf2b5df0c890b0a87c4c3ffe08cd284a85d343fe21f8905f6823b4fe1d74efbdb78243aa9df0c890f0e87c4c3ffe44133e5a90c4c8f5e1e3d06098208c942617930439823b42c16166b0bb592ebc10397b6fb3479b5bc750a307129379213c2e5e0b6139379d68c109d6d6f8bde858542df25daf1dfc9278cbec65634acb7c2474dcde179b040382a9c3d6a3e0106de9ca5c68216e6f848e87aec18720dbd0f5a8301c10b617470b538f8045c21726f8541899faa4df498f323797d1415d609eb043985dcc2c160b732647591beb0de2ae922095e1be6422091cac37c7ecc2ce60b730439879cc2ee6091b054d827acf31d6faf860087a0412b21e990fec59ebee75e090ea3d7c78742ffe0b9d1232825f2975f709506845cebe2c2a1fc52ed78213c855e0cceaed7c32242c2a1e1d0f8987ffc3f660c730b3982dccbe4608730539879cc2ee6092b0bb58286c12360b6b054d827acbe8a42f50b098284c173a5c132ff18298c9f2a1722a157cefe49ec663b52fba97d143f7a58410f3982bcc3be6088b0fa582b2cf1c570af840b87cfcfe5d60af8b0a87f14e85d7f2f8b0a91cbc3f8a16d70f0a8b9c48c5e090ea397dccbc3c2a742f0bcb877e4fa5d732f8f0a90cbc3bf26c2ea197d18bcd85d7d2f864f8205cb25e0dd106cb85d5c17ae742f25e785e5ab25f7e2f0f2b836dc3ede1fef3a1794f3c181d7e2fbd1782ab41bae177704cf918bce85e1f0ea317c33649b9d7a2fa517833641a7e6fcea517c227c1a7e08013e1783204985d7c2f8487831dce85d6c2fba178243a985f7c1305cb5d0be2c2a16f9312796a3c3f66167305b9821cc3ce617730bb582a6c13d65f4539275bf3e15ae71cea7e7c7f9c540a1e150efc87cfc3dde0d3f040b92f3e157e16d729e7c27bc9b9d63cf848e832d416ba17750b818fdfa9b9f0b3f38e75d73e18021f3b0f8387bd413ea0a830b8182f043d3171cf844f9fb3c3ffe162d33475fb3e2c2a1fff33279353ca49e668f063b85cfcf19e74cf043094b3a959f2eb13967cf054c59552cfa45d8bac418b60a5b0f538f804c5961edeba67c58543dbe78cf04129633af19f15fd25275633e969e4a4f0fff82034750a1e3f1838824fc89ba627d302e879cc2ce659e935d1913c4143a3d890b0e52d3ed8fa4dbd0fff967a473ca2be524de8d2242c394d4f8b0a878743e261fff06ce87d0c11860b1d064e9d13c3fc609b319f8821cc3f6616150412967a4f67a2a3cb327c26d42c2a1fff3347826cc949f31b304af5c93eb91e1612a927c26cccd1d624f848d8d01494057c4fad7a9423c3d762b7939dd5d13ebe1e1dfeaa27c300417361ec70b2082d641779684f846c820e2909f4fe3157487ecc2ce60b730439879cc2ee6091b054d827acbe8a5d8ea3c7c7c4c11160c8b0f3985dcc8d1e66f5314787a6c7ea97d8f86638e202bb1f0a132ff18584a9b1f1e3505d182c64187a3a3d051c5e63e14265c130b095a63eb4261e1ca4c7c222c19161e730bb987baccdea468f0f4d9704a9d1f53e337be5da3e14ee2a053347d7c3c2d7d468f8f759ca3af51f6c8f0efb56a3e2c2a16f91dfc91c0ae51f0b1b2fa28284ac51f1e1d0f759748ccde95c8fbef18284ad91f1fe32c475323e55d24362ba47c224c184e1ea706a1979e41685588f8b0a87ffc14ee1e692f875423e3c2a09f91f78830e2fe1f7e130bc957c3e3c2a17b3064f87cfcaaf609b50f7e82cfc157e7817056b87f9c1a7e1eef063b90b5c3ffe17f13487837342f9a0bef2c879108c1bbd590f84068377ad21f0d512f5b8227c18020a890b0a87854f3ee1779057c823e42df253f72a07834441622171105a48285c2cce096705b38e2142e5a172518d48b2cc2fcd540f96389cfdc901e0d570ef79cf5cd005480f860082a243c2a4bb72bfb8fee41a1e5af50b969724c3c1d57f78f0a85c94b1b6172d062782b3cb5ea66b6b9fbc587c936d53f78f0a85c5c106e0c1f06df8793c139e088f0b9685c94434a6612bcfbc5cfc2c2a1e1d0f899f9dc19b217c5040b93ddc3e8608c3066182b0c3c6e161f058e879fc2f7e172d2c0187854c1ee0c550afc8c2c4da0650f7288987a8c164e17270bcd8216c2d0e0d8706869cdac187d50f7b72585abac1ef1e152165975b4e5360d250b5753dde3c2a4177291185fd4c6ee0d570ef79cf5c8af6172d0afc975b2c6ef1e1532a590b2ce53616d70f0a925dc1a4a092f04c782cbca98a172d2e49525de3dbe54c50f1f85cb4d50d4177869c9d66afcef0a890f0a949dc16920c97050b8599c2e5a17250efc89fc4ae8a763b04b3549de3c2a687706ab8587c17de1def39eb8303c93ba172d0efc93adc2fea5d6cb43bc7854af6e17f504068783c2e4a1df9061f8c54419ae205537fe55ede18020a890f0a926dc906e5db725dbc30c42c620c490f6b85e5c2e4a7cdaaedbda6dc1a1e172d28c685b143c1e54c52e4998b6c17ed69b7aa959636a936f1e150f1b85efc151e172d0efc9636abd6f57d7065f95ada9d6f6003102a9300aad6f173f3d5b59adee7762eb11d005eade58e2093f044f8585493ba60b70b62822542f8a) (ReplayFast.packedGroup 5 0x2eb16000610063cb672cf04ad9f63bb003e80133719c2bbd003e0010bde857f4121e5f230b0a85be477f25362f000c205caffec0018b0a8243cbe46478f0b7c8efe493c66e78abffc5b5c151208933f7f85eb4750a451f3967977fc3e8e0a5b058385dd2bbff1e1520ff997fc2caa2467361f597fe123a0c39051c85dd49c0a237f05ae87dd41b7a1e74a0ffdcbfc3c297eff86a893bfc167e72cea77fc2a243c2a0893225f826b4750a451f3ddf94bfce5ff1e252f8254bfe18021e15048e8224c3ffe1ded34bf82a0cf89e58b511bf859543f2a0b2521719b0fc596647670bcd8209c184e17bb05538216c14b60a7b0f2385b1c148e0cad2cbf828d419ea1635043a82d743d7209b90b20824e42f063f432a27835b45909597fb43f879d2d2ff1e15048e9e9fc2caa3e01061c828e4154e4e050bcd82d743e760dbd2eef879d2f4ff6c3f0bcd8341c154e3a7104138309c99f2085b052d822ec110e1e470b638291cbbbe1e750bf89a1fe1802091d044987ffc3bda297f065685904c79e0cb5044182f4c16ba1719061e5eefe18020a890f0a8224c3ffe1ded05a387d1c2f360a5b06ad877ec188e16470fe387a9c7c026bbd31218b2cc16860d430fc98cce42dea08f5065982db43cea3cb9061482c943c4a0a2514bf8590414420de90b0a821bc1a5e084f06678588c11620ba50fb28fc62897f1e15316f829542caa09950fca82c943c4a0a2525cf9a8fc168e17470fa385e6c10b60a5b0f6d828ec3e760a07062387f1c127616bb041d87a9c59660b4306a185c0c167e0c0105448224cd77a624305c1822cc8c7e1635057a859043d3216712611820e43c5255b4a31fdd73c3cea297f34275a8fe167e3a8521719b0fc2f360aa73c1f8b9e474e16c3f8f9d87f1c596667412eef91a7cb6a1783f8fff877b416b60d070b4387e1c154e090d1d388209c184e4cf9042d8296c11761e470f1382e9c148e0cad2cef9777c3dea1e75044198f3abbbf0c01048e828d42c6a0b5d0b2087a6416b20838acefc30041512091d044982a0c90061ef50be085e44146a08750b2087d2416ba1fa30ef882d6418661fa1046987b8c9d7962dfb26f997f4d9be0b3f3e275b37e3e8e0a5b0f5382cfc7c0164dfbacf9b17c168e17470fa38231c2f36085b052d8596c19b60ddb0f9d87aec140e0c470fe38211c10761ea70f43830e414724e05241d9ea7c18020a890b1a821d42c821e99225183684a2be0b430efa8f8042c921f90a8afc2a241126765f06d69a0d4ebc608b306a15d97e11261fff0ef682cfcd06a75e33a47824341a8609cd0659832b4472a1f05336a5b17ea0be179b0f9d87aec140e0c39051c93a3c9c0a1e990b1a9d73aa0bf0c01048e95e7c146a163505ae85904973e44a2abcfc24743dea09f50b8182d74e73e4b9f859f9147ae73f0c01048e830e41472786f06de826f41782544ebacfc24743e0e0887064385e6c10b60a5b05a3826ec2c0e0827065d830e414724e8f270287a6416ba1635234fd2a7c3ce9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9e010bfa982bc121d9e0184f7b0803dc030cd90f9f82a24193ee601530082d25780217e6f300c5fd49f9da601cd0082a2412920cd7710085fd4979d9a01a9e785fd413debc010f6f628063c2a17790efc857e43df267aef100c31dc113ec201864f85854104abc01b54f82c35b0020861059fb5004e67669dd27e78243ba803095f42008205c2dae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fff7a80826cc2d2a768efa80c7bbc1a7ec50115029b23c506a16bee280c58543ffe1e69056b82afc197e0c773b4787f8c2e7e1fe7044f8a81514020a77770087cfc3dbe) (ReplayFast.packedGroup 0 0x3ffec3010b16a740386032a053d47858543ffe1e693347674062c2a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 38 ||| pos 39 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 38 ||| pos 39 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 38 ||| pos 39 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 76, 78, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 38 ||| pos 39 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h76, h78, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b38 b39 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2d180d1a1a8d05460ffe83ff6028c1c8d0646812305ff40ffb862302234011a1f0c1bfd05fec07f83bfa0f0d06fe0b8681c3786c302c342bfa030c1d0d0686c0bf80a1a190d04860cfe804370f060706827f42c180c1a1a0d828300834381a0c0c040d0c06f8203000343fea0ff417f503fac37e817ea03f50efa06fa857d700fe02fa867d413e803ea1ef583bd07bf42dea06f41af5057af017a077e873d419e809ea18f585bf01bf435fa08f40afd007ae1f7402fd07ba85dd01dd439fb0dba067e82dd406e83aebf06ba02ba865d412e809fa1e75863f023f401fa1f7c167507bee06741a75053a809d05df438eb063a023a861d410e800ea1fb5e0fb4077d0bda86df01ed4376b05da01da82df43b681b6a05b5c06f83afa19b504da06be87ad6057c0eb5035a86ad02ad7c0568396a0cb5025a0cbe862d608b400b50f9a83cd05cd412fb81cd06cd4166a03340d3500bec0a68326a01350f3e0f1a838d7839f059f40cfa06341a7d053ec04f8346a0a35011a0e3e870d7061a021a860d418f8106a003587f5011f430fa17d4087dfc0fa837aa0bd5003e01ea877560dd41fbd02ea86750275403ab87b503b542daa06d40fbd0d6ac15a805aa1cd5066a0bde8135786350235401aa1f540f550baac0f78377a075505de01de86d5705aa0ede80d543aa80aaa19558255005543caa0e541655032af8695036f40b7a19bc09bd052ac04a8037a0c55022a042a87af7075e0fca85af40d78357a0abd80af072f4197a04bc18bd045ef005e0f9e83cf42e780e7a1b3d82cf00cf43a7a0d3c053d0c9ee093c0f950bca81e506e54172b01ca009e876541b283c7bf02ca0cca8265403281c7a1e95858f03a540c7a169406950d4ae0a941a3d051e80a507254047b064a024a8625411283e2a0f15e17141c3d038a830f06c54162b021e018a860f43a28107a003dc1a28322a09150fee008a83f7617dc1e15070a81f705857c0c28342a0a150dee010a82f761c140c15020a860502054002b80f7077741bba1fe415dd07f2c2fc80fca1be501f202ee877978379057940bca19e409e500f2c3dc81dca19dd0b7204ee807770f6e037283b7435c82dba06dd82b906b7405ca1ce40ce5fe04e418e50472803907d941ecb0bb203b286d9416c806ca0addc3ac81aca05650cb204b2805961e640e650b3281990299404cbc38c818ca04650c320432801961fa402dd07d285e9073740f4b86e902e9419ba1da40da502d2c09b8334a18dd046e00d287a97c1d482d4a06a50d52006e82a9602a41ca506528129062943ebb8229002943e4a0f240f5d0b92c2eb80eba1b5d05ae01ae81c9786c902c94064a1d240d250292c3248124a01250f120b12818970d120512875740448384a0d5d830901094304a08240025f87f1015741f8a17c407c50de2c1788078a1dc506e20cae8257702e20ce28271402b8038a1e5d87b103b141cba16c4165d0362f032e0d6282b1434b814ba025d871707314198a04c40c5d0462e00c4045d07a285d101d1430bb0da205a280d143a881a8be0544085d0ca2825100174028b0f220722859140c88148a0245c3888188a04450c220422801161f840f8503c282e100e143b0bc1b080b0a1f9d0cc204c2806161e840e850b4281a106a14150b83e700a14390a179c0c850242c01080f3a1f0507820dcefe1704070505ce82c100c14073b0e820682814143208120a1e05c1c082c0a1d9d03020d028281602041c0506ce830101014300bc1008000a1ff907fc0bfc81fe61bf80bf902ce80fe077e41bf3857e017e433f209f801f90f7cc1df02df206f90d7c057c80be7c39f01ef207790dbc05bc80de61d780d7904bc805e059e40cf3869e029e404f21c780c79023cc30f010f200790fdc0cce83ee7826705ee40f721bb8019d05dcc3d3807721db906dc02dc866e704dc00dc87ae41d702d7206b986ae02ae405721cb80cb9f812e062e41d3a08b800b90f9cc2d381e721739034e0d4e86ce7059c019c82a741a700a720139878e038e42c7206381a39051cf011c014e872741938093a189d8227070e4187204381839041ce00381fd9004e85f601f6437b30f8e05ec83c7407b03bb3e0dd805d90cec8276007643db3076c0b6c81b6435b02e3a071dc05b0363a1cd9066c026c8636608d800d90fac82c705d640eb3c36b016b203590eac06ac81566195809590f2c83960196434b382960096438b20c5804590c2cc00b03f320f990bcc03ccff86e602e6407321d980d9902ccc33301332031d0e8e068e814770c8e0f4c83a642d300d321a9982a600a6439320c9804990c4cf044c004c87c641e302e32091d81c606c6406321d180d19028ce1918011d048c8046078641c330b0c0f0e838740c3034320a19f010c0b0e8187438301832041986060206400321a1c1fe907f4e0a1c17e903f4808706fa417d301f40ef4837a42bd00bd219e9e09e801e90f74870703ba4183b020e0b7481ba435d005d21ce9c19d009d218e90474007487da60f6817690c0e820701da7e1b680b6901b4875a035a40ad30cb404b4805a41cd0003a1fedc0cd034d20a6901340e34831a60468186907f6821a001a43f53c1f502f5217ed0dd405d480ea61da80da902d4866a026a40fdb806a07aa41d521bec16a90354c3550155202a90e540654f812a062a411520bec00a90f94c1e502e5207290d94059480ca70e940694814a4325012520129878a00fb41c521dec16290314f0d1406f6828a42bd804521c29817b020a4005219ec0fc904f6e17c807c90de482f2007b407930ee40f7683bb42dd80ddbf86bb02bb405da0dc805c90ce4c39d819da04ed07640b6481b270d64056480b24399031da08ed803b07db41eda176c18c90464f00640fa483d240ed836da0b6d80db02d2406921d480d4902a4e1d6c094900a48792039242c9306b6032486924149004920c49f022402b6865b412d81092004987e203e242f120788016d0dc4e1e6c1d8906c48162039b42cdb0cc40336869b403103d120a6de0e881689034486a2009b415130e3601448722418d808da186dc191010da04890c440444802261f080f090b8486c2001b7e0b0803090e84814206424121300840f0487eb41c102c120609c3410141202090e0407d685eb60c0804090c048202000243fe3c0f581fe217f103f80df886eb60bf003f105d6877c037c40be3867c027c403e21ef00ef10b78c0de035e20af101780e78f833c013c431e208f000f10fb8c07583b5a0f7106d60bb881dc70db805b880dc43ae01ae20571865c025c402e21e700e710b38f033802d6866b4135814e201ad809c071c418e2047018710438e1eac1fb107d881ec03ab407630b560356836c40b603363fc136003621eb107580b5886ab60aac02ad035880ac072c40163872b07cc41e62173007310d98c16603a620cad06980c98824c7804c078c42c6206301a310518c095804621c3106180218860c70c560418800c43fa01fa208ad81f406f4417a200ac1f2d0796f85cb01cb43ba20dd005d10ce8c13a003a20ed10b68036886b4705680d9682cb4065805a21cd1874b0334409a218d008d10068f0fa8069683d442ea00ea21b5182d4014b406a2192c1d5106a8e1950095100a8839405944125b03280096869443c5814a3f01280e288314408a01c5a18518214001443f220f90179103c8e1b900b9101c88764058b40c5b02c80cc88264403203d220e91e169006910d48868b028b4152301480e4883244092031220091c3e201e22171103880d8882c46022c03110e16830b07447c08581a22051104880088860b61e100e110b088184020b41423830401044302208101fe107f0c0fc037c20be100160ef08378785780178433c209e001e10fe6c3dc02dc206e10d70057080b870e70067083f3409c02f9a18e18238003843ec20f6007cdfc37982ec20bcd03b00db080f361dcc0dcd01b08173075841ac381580658412c219cc09cd00e6c02c03d9a0ecd0b66036686b3782b300b3410c21ccc1fa10666c1f40099a17a10c6604668033704d000d083a842d400d420aa187d300a841e9a1ca00ca1f0ba603a686d34169831420b2180c807484069a0d2005210c90e092001210f108753035341c430b1002a682884329838420421e094c014d0c108793000841c9b07e00be081f042c980c9a1bc1c178007821a4d0ee00526809361c4c0dc10ce0827000707e1ec00ec10b6081b006b04158301600e60833041898089a18c1c309801821f41042607a085d06004c07410da087e302d040683c1f181a82178d03c600a086e360b8c16410d208290009043883831006104071a084000410fc0c1f002f021b8105c001c0f8760076341b020580198104c0c03003d020e810b40034086a070540014083204090031020881802007c041b1a1700058d0cc6f04c6058080c043a000a0219018040006343c020e0016010300e1e8c1a0107468280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9305c98798a4f5308f1060d8786c1056152b0f35829ac69c21c890f5882dc253530c010ed6821a43f522ea98af682064388126a986008fdc42b3217e90a348710279530c010bb085984388124a9847887c9415461fff0b9687e14108a1e090e84858a439c92b2985518528c6a6226a10f7e4b4a6109a3cc89a94c56b42ffe0c0b0525875543caa1fed0b6e4b8a62b5a1ca30a36871b43cc52a298ebb854f43ebd22298e54821e278530c090b668798a6853083d04ee857b270530c01194082d84500120299000871027f931e9117e4c2844181137c98b928728c3ffe34c90b6685b4c2ba61e530fa98732c3de61e630f8985e9243931ff306058794c16a61fd304e98562c659309ad1164cd3243d593cc98e958b404519134c98fb8879444e9209509464c7f2c2c56082b0f1587bec100e3a1093a4c2d242b120c0895a4c7eec741223498f15855ac69c12d498f7d8228a6a930c010f35855ac10561e2b0435858ac5c9317711b24c78c4388126498415879aa74930c090f31870cc29a609ca9e24c5c9417921ffe9a24cde2416e23e090558879ac6f42082b0f7d8e8426f13086b0b35820ac165617fb05fd8e8427b130c010ed68fdc429420819130882b5263131fff0bd0879543fe60c0b05058794c16a61f530e658562c299609ad1d8487ab271130b35058a82b545e120c0d055a4bc2615461fff0b968ef82761317250e518741479a21cdd0a918d4262bc6250985898798a72131dad0b6a87b543f2a26109f04c23c416e2177105588b68274130c01047882eec3f76147b0415878ac1656086b0ab5874ac16e217710518878c44fe31c8905588710257e316130f624cfc63b5a0c1b0ebd8abc25be30c0105dd851ec10560b2b04358306c3a5617710acc89bc63d821c409d78c5e8412ed2af185fe877f445e33f710acc8747438ba15ec9278c300410d60c1b05b887c847ee31f25055c826626ee3082b0f15821ac15b6156b0b6a8d38411420b709ab8c5b543daa1dfd05fe851742a3a15ec9f38c30043af6177b0415878ac3f961e6b0e3587b6c43612c71860082eec3f76147b0415878ac1656086b056d855ac3a5621b09dd8c30042ff608070503820ac3c560b2b043582b6c2c560b6b10d8c7b54388234e114584dac610561d7a9358c30043df61dfb05fd820ac2a560b2b0fe58276c2cd620409458c27042ee130b18600871ac3db62f3185b8822842da927318ebd85dec10561e2b05dd85fec2bf620e09a98c7f2c2c561d2b0415878ac16561efb0403851ec41c126318fe5858ac3a56082b0f1582cac3df608070a3d88d4270631f710e5187ffc3fe60c0b0f2982d4c3fa61ccb0ac58a744135a1ead16e8c2b34399a25d18604858b43cc529d18fb885c943ffe15c90ee4830226da3158b04d649b463d621c889d68c794c39952ad185518524c1526150c9e68c5c943a0a1cdd0b2a8748c51a30a0b1868c7d4c299520d18ed68517410a92f518592873926ea30bd50f2449d46180208f10b18830c47dc123518ed68a44415452d518600823c42ff608070503820ac3c560b2b0435858ac16d631909d28c300411e21efb05fd820ac16561fcb0f35859ac632128518ed68528c11460ac30f618da442bd927918600823c417761fbb0a3d820ac3c560b2b0435855ac3a56319185b885dc438821eb118704da463b5a0aa3058e87a0c2dc617fb0415821ac15b60b710b0682b525123082b0bfd4c2462b62179505b888e042da937118595856c45b013b118f9287b24121a1fa50e3a8244a5a231dad0a518228c3b063fa09488c528c11460ac30f6185b8c3d0615ec9308c74542bd93a118ed682a8c294608a304c18760c68232ca10b71490467fc21efc9c08c298416c21c409808c20ac3cd634e09ff0c76b4294608a30ec18ba8277c30b750fba8304c3f9923e18bd28f7862f8a0c0896f0c300411e20b710bb887ac414621e311f70c72243882156b0f15858aa75c317fb1bd0820ac3d623ce1843582dc259c315250e724d38611e21f250be4820a4391130e184188722241c335a105514fd86294608a304c1889824ec30aa305dd87eec10561e2b0ebd87bec100e1efd0a518228c130639a090b0c2a8c3af6177b0415878ac177617fb0afd8da8244c30ac30b714f1863b5a1fff0b96870ec3df61f35045185ef47f431ec30af64be862f7a15ec9bd0c23c42ff60a07041582cac10d60b6b1a504b68614621c889ad0c228c534239a18a4985b8a53431dad0a518228c3d062ea1842e857b26d4314a31350caa84754308130b714aa863b5a14a304518247459431cc30af64d28639120a310bb84e28639461fff05858732c13ea2f2186168798a6e431ccd0f3149c863f7a15ec9d90c25dc2f420bee9990c794c2da523218aa987b4a7a43082b04354b48611e21f250ed682a8c391214490618873942b7216930bbe82c9410ba1c5d0bfc488863b5a0aa30bde821f4410124218600823c42ff60a07041582cac13560b6b0aa8875441642254099e0c300411f62141059582c843b5615509ce0c300411e21d7b0bbd823ec10561e2b059587f2c3cd61c6b0ed58ed0279830c01047885fec100e0a070415878ac165609ab0435858ac16d63b418aa88754438821cc10f08879c411921c8892a0c26443ce208490e444c506145a0c0890a0c23c43af6177b047d820ac3c560b2b0f35871ac3b561e710aa887544109209910e444c1062d621c889020c71042ee209c10f6a4de0618021cc10b6085dc43daa238185358f6062a5609da96c0c59ac16e13581843e85b8a4b0315c304514e6063b5a0aa30ebe82df42bda0bbd0b714da062e4a16450e548556255031d7d0af64ca063b5a143d0aee857b259031dad055182ff43bfa1fbd0a3e882062bda3f018abe85b8a5e0308010fb8825dc29ee35009580c30043b5a1fa904348e0025a030b2b0a3d4d4063d020c090ea98a40616a614329880c253438fe3e018f9282a8c10a61c530b714e80618021dad0acc826643f5208690ef482fa4700315ed1400c71046003147b1000c2cac3a55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8985ac7c942f861e2505fc873943e8a15b89d9ac2a8c17761fbb13b0820ac3c561efb04038228c29460ac31d50484d611ba3cc49f1ac2db416ba08989b1ac78ac2ef526358ed887fe2746b1dad0bb68c8d61546096305de8c652586b1dad04518a3542945383597ca87ffa506b27210f7e4c0d61802177105b8820c46fab09b10e2049f567fc21dfc9deac57ac3e360b690bac48f563b5a17fb136a820ac3ae21efb04518528c3b0615750af68297415a926d58ed685fec3ff6082b051587bec3f5608a30a5187ec451ab1d8304e1857b241ab0c010f7d82fec10560b2b0fe5879ac2cd634e110bc4f556180208f10e6882b443ae139558ecc87b6252ab1d7b0bbd820ac3c5617fb0afd8e8424cab1e6b05b5820ac16561efb050388d4258ab1dad0f6a85b542f2a0b951f38857b42a3a0bfc97cac571c111a1ec693cac7ffc12de088d0eb74ce563ffe14df04468737a5b2b0a071d084d6563b5a1ed50b6a874547e7131958bbe87bf2432b082b0ad88f3825d2b1e311c44875c24d2b3c7916888d3844c921efa914ac23c41546174d0fa687832492b08f1044485224298e0b3514f44fc56180208f10f92876b415461fff045c872e4157216b90fb2823943aca24e50af085f841112148905c08eb943d8e14c7059a8785453f20adb0b6d8276c7cf2082b0515854ac3e4e1feb053d85fec10760a6b0e46828d42b8e1487047e85ef410fa0b710af685b8c3b620b950ee18586412b93ae58fff822342d1a15c70f938ee14708a14c69272c23c43b5a0aa30fff8f694169a1f4d046685f9c121217630b6f82cd414ae28650b9f822342d1a09bf0fbf8e11461220adb0f6d89ac410561e2b0451825ec2ef61ec30af685df42f7a16fc9432c30043c2a29f90b6d828ac2d56083b0e9d870d416ea1cc104484f69611e20aa31d628599c3c121d630e37830043b5a1fff0b9682cd42b2e292504b7822342d1a1d6f0ef78e11461220adb0b6d89ac410560a2b045187f2c107609bb0f61871042f9a15ed1bc0854542f7a09349492c30043ffe1e1514fc82b6c2db609db0415828ac2a561fcb0eed85aac10760a6b0efd85dc43c621c4104488c2443ade1c8d0ef78528c12ea09d50e1a4f7162e4a1d0504828565c3bde29c58fa78c7162f0609310a51855e413f626c585158766a758b3c05174287e5c628a08de9e62c2d7416d92cc58b6c85e92698b1f710b928728c2a8a1d451d2448316108609129fa2c55142f492f458f698dd162aa61db293a2c28ac3c0e091295a2c7dc42e4a1ca30ec282e142f4935458bd2895163a8a1ecc9ca2c5aa416d929459e9087f2a628b0c01047882cd4708a3091056d8276c1056152b0fe5879ac14d631909a22c2fec6e223a509c22c2cd47f0928458fff8215c2d1a0b569fc2c76b43daa16d5048a8fce2770b0adb04ed820ac2a5617fb0efd88d426b0b16e30fc18e616139a091294c2ca7e411bd31858ee68244a430b15450508825625d0b0c0104788734415a21ed10b0485424294e1dad055187ffc2e5a17710435851ac14d6166b0415828ac2a560b2b0f9d856ec3a7609bb04ed82fec50a217170b4685b9c53f22f090e8a857b4172a090d0e868724c16593c058600823c43ffe3bf90e688279c111a1c8d0b738529c2e2e37890bb84efe63ffe39f90e4685a343a7e145719bc8a7e439bd39f99d7c87f7a53f30b3512344c7e6100216cb127c82d4c18221d530f404ebe63ffe088d15bc85f7a45f32aa10b7e4f3e6394617e305f18556249f308010e6585b2c3ca60b530b698754c2ca209510b48889e256f323790a9f4cde67af20c0091bccf1e43f2d3d79856d8276c1056152b0fe5879ac14d621799f048b9227cf30adb04ed820ac2a5617fb0efd8e84264f316a1113cc56843d013c7994648de2450f20c00923cc2b0c132538799ec0877ea50f3344917244c1e679523bb90a4b4fee6180215610a30871024f7316f30bd24eee670220c0095dcc2cd4298d33b99a7088ee67c122de09edcc76b46a7233989adcc5fec2ef62c809cdcc5ffc149608cb1b5c486e62ffe1c4b0ba58dae63dba1622935cc74ec13762f08955cc5c742bd932b985158226a457336191c8c8aba45e7134b99fb8892e6535215989c5cc7814298528b98fda830743a820a149f9cc2e542bd92f398ed685ddc67e2082b0a6d8776c2ff609d51f1c8d4e63db615db0f1582cac2ef6091b15784f8e63ee21fff152c826b43d16098b0f298554c3fa61ccb0ee583024151237d9046f4c0e65fd2177a901cc770c2afa099297ecc2d143fc537d98600876b415461fff0b968a7a416f6177b0515878ac107609bb0b0d8fdc42b3229a9106c8d664673217cd05098d364122a151517544d36618021cd5051a8528415821c40906cc30043b5a33590f0a873543cba14a10a2a4cd662fbe1fdf0b928728c3ffe172d06168243c3cc615450f7182c0c2f9a1fe30f5e8e26254b30c010ed68533411be29e905bd85dec14561e2b041d8586c7ee215991c4c85ef42bda1e5d164c4ce66131a1ed50600826345a3135998600876b453d20b7b0bbd828ac3c56083b0b0d8fdc42b3238990bde857b4172a2c99840c87354493315150e204e26618021dad0b1a850d42d821f1d17544dc6615b61edb1d8cc20ac3c5617fb0bbd8a7a27a331ed5168cce4246a330b150e20494663c561eda9c8ccb0643e4929198f28825442d220a1106088bc026c331f710f9287ffc145a162d05a48d06458330ab90bbb4d0663ffe3ae904d68762c3ea615d315748dfa25fd31e2b0b0d4dfa62e4a177719f8820ac2ff621e91fb8856645352090f059c8794253d30bfd1110877f243d3161b0f1585dec17fa28e90efe4eba665d22ae9859a8237a65d330e905fe877f42eee33f1041585fec51d32221046f4c3a63946177b0f158586c3db62a690f318732c13961e530a6985b4c386617771fb8856645352090f1f34c5c94167234c89b34c7c94185215110ea84a9a63ffe1ccd0bef87f7c11be098d1234c78543da938698af6829a4388130698b928728c3ffe) (ReplayFast.packedGroup 6 0x1fd30bc587a0418120b6d0b5082a443dd22edc9551c2b6c13b6082b0a9587f2c3cd60a6b1a708c28a51470b7d0b714c28e180208f105b885dc43d6215b10e44820c4388133238f7d8c04468893d238ad6852642d3a17189291c5b2c60d139238600878842a4216389091c2da429b13e23841582eea5c4728911f004d88e10760a2b05bd4e88e51221efa9511c794c399630689111c7d24104a1e629611c5c942e720b39043b4e08e15ee1ca905e74c08e664217b29011c76b415461d8304c1882024f8708f10f928b70c29ea14490bc4873925b8708f10f9287e242c921ce494e1c2a8c294608a31ff08260c29261fbb0b718ab0e3c5608069961c5c941672153905fb4b30e29463fe10bc18760c1776082b0af58306c2ed215989ba1cb50c4e871efb0efd820ac2a561fcb05dd8ba0a5a871dad05518228c7fc21493042e82eec2f76082b05158306c2af63a010bbe4c90e2e4a15ad0e5187ff410060a030aa785abc105e1c8f0ae2828142c8a1cf9043c8ae0e2ae61e530b3948e0e11e21f250598828242892178917a84a60e11e20aa305a687d343ae92e838f0d8d2e26d0715d319a687d4c172632838f7985e92450717250b298754c3ca60b530e7985b2c409930838e3e87bf43af6177b0415878ac3f960bbb0b0d8d2e246071d1d0bb44f40e180217bb0a3d828ac16560a9b0e958b00c38813e038e3e87d625c0716ab0ef58226c44053a038555857ac3e3622038a488b932780725190bbd4b00e18020a390b90870e2700708010e548da042b661db30f298554c2ca608b30f4085a8415d217189efec7c6c113635fd8415828ac177609fb1ff04c7f618020bbb0a3d820ac1656086b0e9582dc42ee209b11b244f3f645ba24fd0b938eed249fb17250f92876b415461fff18ee85cf4397a0abd06138589c102e14b704778527c38fe0aff0fb6853b416c620d51a5a8528c11460bc90a8185e0c2f9e33bd0f7e85bf43c7208b90e5c82ae428ca1e650f278223c2dee16450e5482414437933bd8ebd85dec10561e2b0f3582bec38d633b919ba8208a437b0c010478854d46fba1caf16da8cdd410d6146b0415828ac3f961e6b0ff585a6c3f36163b0b9587dac3bd61d3b0adc82ad42ad2343d1d1e871043c321e310afc85ac43912363d0b608292416e9363d8ee0879d43c913a3d84d8857e43ed22fdd0b8c85e842abd343d8f99822cc3ca615530a39879cc7fbb09b9043c4bf7653f209de9beec20042e4a15c51a6685a842b4231f90f408c1a42ca617a514eec794c39e531dd856388bd243bb1e530b294fb762d8616e2976ec79442e3226dd84e982d4c29652add85be855f43c3122dd8600823c43e4a1dad04e48719412ca1f650be4820a4561a15e10ef082f842c8e17c705138589c164e172704c082e046ada09871d768a554713a1efb04fd877ec10560a2b0a9587fac2d361f9b0b1d85fec3bd61d3b0f038786c2b323f7114ce87fa42bda1d830f8e871a42b723bcd05fc85b0c7839299d8ed6876e4638a329d11f687bf43a3a17690e3e8531a653b0aa3198e85b8c1306091304e68531a713b1dad0a518228c74221d830bfd857b41056165d060d8fdc2663b0aa30f7d827ec3bf6082b0515854ac2d3617fb0ef58226c3c361db90b7185664638a32b505de85da2783b1dad05518b0d43df61dfb0415854ac12f617fb0f0d85b8c7ee215e90ff48c8d42bd923ed85be855f42a312ded8f568798c75a21e8a9cf6c5c9438f216730f398794c2aa61ccb05798813275db1dad055182eec2f761fbb0415828ac3c560c1b0f7d8206c153608071fb88528c1146165d04c185b8c2d861493051c854626adb17250551874642e7229ad05dd85eec3f7627610415828ac3c5615eb0f8d82b6c2cf61efb0b0382a6c100e14a3045185e0c3b06098304238b9342dc60a7d04828761c2d8629f90e2389b343e8d29ad855187ffc2e5a3e791bc48a5547f1a1efb04fd820ac14561feb0e4d85a6c3f36163b0add85fec3a0e1deb044d8236c3a7609bb0f038b734388e23cd04b185b0c585a1db1043882ad4545a1fcd135c85dd43b0624950a4a4a8b63ffe172d1c16874b413252c2d8eb882fe4126215b89c16c76b416fa157d0af6878643b0617150ffc8ef363b62087119e6c2ad43ee923cd855189d342dc52dcd8b9287de42c0a1db918e28211c5c9a1d871366892543e8d26cd855185e844e9a16e31a6685e1c16fa0a389a66c5c9411d215c515264a3363b5a1efd0abe857b43b061715044e49d36130614c7043e8e612669b17250e5185b4c2ba61e530fa98732c3de630690f3182f142f492e4d8ed685d6411b21d1d05b44a9362e4a16450e5485c64589b1f330a598794c16a61ccb0b798813660d217a49fc6c5c943b5a14a304518b444586a3a110a8185e0c3b061c470bfd87fec47aa26d50423857b42c0a082b051587d1c3ae2165d1dea82a6c2f4209d10a1c8761c2f0e16450e54823a438f217191386c79cc2aa608b29586c76b415463bb5106a8d3843cd6156b05b5820ac3c560b2b0ebd87eec140e3a110e5e82af43df9320d8bff827fc124e16ef0a7f88354401a22f510fa8d382401b0c010f9282a8c29ca1f930a2985b8c2ff608070503820ac3c560b2b0435858ac16d6217890fac55ac16d61e2b059587eec5b293af585dd8b7c4105624f0917ace82478f13cf58bff852fc2a7a1f76927ac5ffc2b4e153d0b0b4c3d6741215ec907ac5ffc4eea1ef7049e875da4eeb17ff0a9e82cf43abd3375847882dc42ee209b10b58828c46a921c8894bac30043b5a086b0535820ac2a561fcb0f0d8fdc42b3222758bf487fa470d12c758f4285214145d24759f0082ff270eb1e2b0fdd4a1d66c6a15fa983ac218438812075847882a8c3f0a144514e249ed67a420bba9ddac76b4154616030eab8835429452db58f2b87bfc395e20d512c04a6d618361d2b1354486d63b3617789f5ac5acc2f6639549b5ac7c9429ca3ae11f004aad63b6230b4995ace2d43e4922b58b92823a42b8a14f89a5ac2b6c602233789c5ac51f4158a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20c495cdc7f2c2c56082b0f1587c6c41960b1b134d4e66e6426159894cdc306c1436082b05158546c1136269b8fcc87d627537159b0ecd820ac14561fcb050d8c72c2b31249b8ed682a8c4196082b05dd85fec2bda16e30fde8f44a76371c7d059a82ff26637158d1d9a48c6e10220c089e8dc7dc42d1216109a8dc7ffc13a6158b11644a46e11e21c890ac88d86a7c3709ad19f587ab26c3708f10f92876b43f961e6b0e4d82eec391229a90af6824943afa1638980dc548429c1201b860d87c6c662616989bf5c56b439461ffd04018248a67d71fff05668733469952deb840088d2c3ca22eeb04a84a7ae2c2a1ed30aa9877ca7dd70acd18a04bbae18423f6a9b75c57b44dd70bbb0fdd820ac3c561d7b04038f8042bf934eb8f9285a6c3f361ff9040282c142b713f6b84a087a025ed7158904d64ddae11e21f25055187394446609250b7187224179a1e8304894e5ae3e4a1dad0ebd82dec10560a2b0b4d82eec3b3615ed0f348510c40e53c6b8f92876b415461fbd0a3e857b417761fbb0415878ac3ab608071f008b3842dc533ab9c3a857b247571d110e3e853625b57151b0e4d85e64147139ab847887c943f920c290e444faae3e4a09ab0ad5820ac2a5617fb0fad8f4aa455708c10bac4f2ae5c560c009655c5324132534ab9605858e24957169b0fcd856e43bf130ab8b92874e439523d229795c72242d8a16e29395c28943bf13b2b8e4485b8c1586092d04c94f4ae7c021ce49695c230429b1352b8f2985e2a4a5709b90fdc4e4ae2e4a1d050a4b4c4ae2c2a15549095c2acc29a6160a9715c54843c31362b8f92823142a6217789515c548c3a46222b84a18f0ae16061e629615c2dc4606a30409215c21ac2ad608070f388f8042dc616b10f1287224118a3a4a95e5c2eec28f6082b05958a6d25b971dad0551872f4157a09fc94e5ccf04738131cb86008258460e93ecb8fe5858ac3a56082b0f1582cac3af608070a3d8b202599715050b414d32e3ee21ca30fff87f4c399625d09065c566c4f162f4b8a2185de26e972ee30fe549d2e2a4616530f2985d2a669721c90fff48d2e3ffe16530ea98794c16a616d30f45850cc6591214b8400856b42dca1ee518c4825da74971f2505dd87eec10561e2b0ead855ac489734e10e724e12e2ff60a07041582cac10d60b6b1bc5cd3842ae1278b8ed68306c2b3616990f3c82fa42bd215ed0edc821ec5317152b04cd4c62e172e1e8d05ab4fa2e45061e809745cebcc3f35368b9fb985c924d1717390b924ea2e5ba60c009545c30043e8214c10a7a4f22e2b5a1ccb1f8585b2a49170c010eb08db4a51170c010fd08798438813f0b8f2982d4c3e66084b1b0582db256171fff0b96885843bfa390b0afd878ac7815390b8fff85cb454160bbb1f05c20ac38761f349b05c537456e5260b8f9287a1429452a0b8f9282a8c3d0a36a09e05c28ec3e692c0b9f71875ea6817162b1205cab0c7c01380b8f7d8201c28f61f250b428aca25fe7148305d44dfce123a15ec93f9c7c9477721e8513184cfce10021f710bc58212c28961e5305a98534c2da6143304698794418120a910f404ebce10561efa9579c7ccc38963d23056e8526259e7092d05be891e249e70b6d056e85e2c3ca61c4a9079c554c3ce53f738b22859625ee70c090f3185d1476e708250bd24adce1352149899b9c26a46ae61719047c826e26ae715ad04d4821e42fda149898b9c20043ee21ca30f3188a0c399609cb0f408794c29a616d30e198878c3ca124738ad68fd8c293128738b44825645765207385bc85de4160a1db89bd9c20042b5a15291d594aece2b5a08990b8c8207417512db38ed6875d416ea091d04988710a636717250b9c85d5a7d671e810f5485c626d670b8b0a69827ca756708010ad6824a42e3217569e59c23c43e4a14850498873942ae208c51368482ce172a09d50af685ef44e671435051a85734112133338ed682a8c157a155f059a8eee46c6609fc9499c2df43afa21338b71857b45c67387504034d8ce3af62633841587f2a746717411519c55c412421c409119c7c9416fa15250f7e873943ef6152b0fad4c0ce13aa1e349019c30043e4a0aa30a90878847246143905be85e647ba70ac50b714b74e2a421e210a1c4974e3d9a16ac9ce9c71d43c6929d38f92827343f0616c505628a34a6da71c610e2049b4e180208f10e6882b4411ce16e70a5385d9c5f26238114fc4a34e29ea1e350f18822427ea70aa30e3e85ef42c261dd50f628710c4f8523538f1585d6c39c92d5385958281a6aa71dad0fe5858ac10561e2b0ebd8581c100e1efd1329caa0474a70aa30bde87bf416fa35849e29c23c43c622f930f5887224162230538ae68792240a7082b05dd8dc625f271f250eb882d9412e13b938ed682a8c397a0abd045f8277c53f20b350f6d8d8d413f931938f5882c32432709250e444fa4e508a17970eab8aa4a4d271f2505428aa8a55270b3514fc88a4e15b6082b05dd85fec7c0237189c49c9d1416f5289386008ad247b1221129f89c281c16560b6a9b89c770c2dc527138400825442f8216509989c7bf43fb21f589e89c2df43df92d138fba82dd418261c429c89c5dc416e20a3113684844e38823e138fe5858ac10561e2b0435855ac677132138f928306c3c3627a90415854ac10521fcb0f35829ac61453fe38ed687f2c2c561d2b0415878ac16561d7b0403851ec7c02283492f1c5a6c3f3615b90afc4c78e2ffe163e90f1c2a4418113ee384158726a5dc7082b060d4db8e1836082b0fcd4eb8e10021f710ad68208415220c090fe9850cc3ca60b530f998212c7c693f639e918ed8a5ec721dd13314dd8e12a226dd0a4c4ed8e11ba0b6c95b1c20043ee21f5104d38769c3f4e1ca916314e58e180209c10ae085de242c70aa30a518228c2b0622609331cc9e410013a638edc855e254c70bf70e5487a3a44c708cf0e548283a58c708010fb885c942ea208d10bd38769c3f4e1467115a8591457061fb895d1c20042d4217190410879425b4708010fb8856b42ca6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5505aa87b94425e092905a08787453d62dea9097c20042b5a2b0f0a4c8e53c128208b304368554c3be616149617c23c4111239569217c5c943ffe33cf05a885c1c2d4e0a670ab382f9c2ece2d4f0ad34cf3e2e4a26cf0ac28291c38ce09d705d785dbc10de1e770e6e874147892394e9367c5c943ffe30cf0e938245c2b6e1eef0acf875fc2ebe2d4f0afb4c33e2e4a1fff1e278233c3f0e1fa70e6b8733c38ee174f0ae78b53e39ba1d0505e48e53e2e4a1fff0b9c874d42f42149919a5852cc3aaa0b5505a98274c5bd53c4f8600876b42cd21e69147b820ac10d6176b0f8d87f6c67ee3e010ffd8201c180e0a070515878ac2a560b2b057582a6c3b76162b0fdd85c6c16d61c410af682f0428be17251f87879bc2c3e0b3f0f1b82b9c2d8e39770fbb4fc3e781e392b108787f8478923d0e9587c7ffc3a6a250e9187c74d442953d0f8fff874d4292e250f8bd085c9439ba17391bb14843e11e208d90fcc875f4183216390ac8872242a6230529e07c300411e21fff0b96824c457ee1c890558879c42ae21e210ec6854b43d912bf78f888c14a67ef08f10b9282a8c3ffe094d05a682334178e1de705b78797c39ee1d050e6e82f243a6a17390bd08dd8c66961fe105aa85f943c6928f7860085c943f9617fb0e208f80462020bc105e38779c166e0b6f058f8797c39ee39778e8287374100217250fff82f243a6a17390bd08dd8c4696334b0f408250416a9347799a5875545bd60b54943bc7c943b5a0aa318d38fb9c2aca14e50e298214c456e0aed0e5e85af42c4e0a170be785ea43eb21f1b044d820ac14561fcb050d8566449161e56915bcc05c38fa2a3705a38759c2f5e1f1f05cf8787c299e3e010bd485fec100e0c070415878ac2a560c1b0f8d8566c682e1e9b0b8d85a643eb209310fcc879e42bd21db8951bcc0dc3d9e173f04b787b1c157e16e70bd48d25c7c0130378600823c4154638d70a22871143c8e16670af787d3c2f521f590f8d8226c2936082b0515878ac3f960bbb0a558286c173634b90b4c879e4491631cb0a90874c429c138d79cab8955c2f520c2f04338773c7c0217fb0403820ac3c560c1b0b1587eec5ff634b892abca95c7f2d39578600823c42bc20be10a4485c9c11b23e011d2bca2443e352a578600823c439a216d10f848745c10ce3e010f3c85fec1056159a9fcbc30043b5a0aa31a4b8f25c2c0609030617825e42b361d9b05cd8ea6c10560a2b0f1587f2c29560a1b0a4d85a642b3214d912458919a792f2f170ee78f802692f17fb0403820ac3c560c1b1a0b858ac4d8d2f1786008c85c12622b9b12458566418360a1b0f0d820ac1456152b0b4d8226c3b360a6b0a6c879e43ce217111bea876e2642f3417041585fec14ae3e009a0bc300411560c1b0f8d8899a602f0aa30e378207c3bbe14c70b6f8239c159e16e30bd485fec100e082b0f158306c2c561599124585e5a7dcf1dad05518cb9c397a1c7d1e538537a65cf38e712738f29c29be096f15b34939e794e1e1e9c73c7c943b5a0aa3055e85af42f9e1efd0fa285ea44d752b67959d8949c3d9e1ec70b7385ea418021f25129387b3c2e7e1f451433820ac11560c1b0f8d8a91c44cf16990acc88eac29b224678a9085c4429c128678fe5879ac10ae3fa78f928d384491630830acc8286c2c36299b0515878ac1136175b0fac820e439c931a7860087c943b5a17290f94822a4386e0ad70b4c871f463753ca7847882a8c464e1f850e228791c2cce17af0af787d3c38de17a90e3e87d6464f63eba9193c9f1c404e1c7d050f8949e180208f10f92876b4784e1cd10b6882c243e1208670fa285ea464f62aba9e13c23c46f8e1489042385ea464f6355b181d4809e103e14c704738df1e6e0e2bc693e3c777c38fa2b3a95e3c76b4758e1fbd0e3e857b4159e0bbb0a3d85ea410560b2b0bcb8306c3a5626c7924585662758f1f2518638773c2dbe0a570fa285ea443b62a4704158e36a618f2f471c1d8a0ec2f2d2f478f92876b46c8e0acf0fa285ea412622b9b15238922c1056159905dd8286c2bda0a2b0a21886d26c8f20471aad85b3a748f16b105fc4a91e18361f1b0ebd856643eb2201b124587e642c561e2b058d4811e18021dad0551821a4560215ed0e3082eec2f761fbb043d8c20c10560a2b0f15854ac10d60c1b0ead82bac10b6155b0abd855ac13363f711d008d3842e421f210f3885df45a421693054987b226e0f1dad0e768841c2f5216ce9983ca2442dc52307855187f2c2c56082b0f15875ec100e3f010f7e4841e3e4a0aa31bfd8c9ec5b761dcf0567828ac1856096b0e8d8226c3ff6237b056285b8c2afa308317fdc922c2d2d37fb8f9282a8c38fa147d0b6f82b3c3e8a179704988c3ec10561fcb0f3585a6c2ff6248b1a7085b8c2b320a1b0b0d828ac3c561d9b0bad879e439ca1e250edc4c3ee1836159b0b4c856643cf21fe91245876e45316092a91bdc300411e21f250a6c87d642e221f110fcc8710439121d7d05f485644124a34ab0f7e4c9ee180208f10f9282a8c3e8a17a916dd828ac3a36089b0a6c87d642bc21c450fcc875f417d21efd181c85a625b771dad050d82dec2d321c5d0f7e4c6ee3e8a3abb050d4faee43b638db041587c6a4d770b7b1d5dccae43eb12abb8f3c8566c3b360b9b0415828ac3c56151b05dd85fec16f6149b0483857b43eb23a530fcc4acee3e4a1dad05518580c12061727061787d142f5209790acd8766c1736082b0515878ac2a360a1b05bd8526c2d321f59198987e62707717a90b4b4a0ee2d2e303b8600823c43e4a1f4510ed89b6c2bc20b810a6c8226c145614ab050d82dec2b320bfd0b9a8538243b71dad0b88874c454b614d8936dc300471b6082b04558306c3e3616990acc88eac603538db8600876b43f960bbb0e20857b42e2a1443044e871ec14560a1b0b4c854842b31355b8600823c43e4a1dad0fa2824c472d6385b0af082f8411b22a5b8f8d8526c10561e2b05dd82e6c5e9615ec9c2dcae6c49161599050d8a66c1456249b0f038ee6e139a) (ReplayFast.packedGroup 6 0x70e1840087dc42e4a15ad0e5187ffc94c21499044c82aa4ecc21e530e7987a2c2e9637eb0a918748c16da0b030fc58212c2896155305a98534c126614330b658234c3cc61e810b8982c4c144208210bd282ab43e921d8906045d9862b5a178b0f1f82db28cc31fff05da821d4159a0bd0a530c56b43e661cb30f2987d4c2f1614cb1bf582db298c31f030b54951863a4628df0a4c5118690c20800bc30c512c3d0214d3046952186293208990554981863dd21e80a030c76742aa97fa18f2982d4c2f1614b3046582db4113247a185ce8548af7431f710ad68728c3ffe154d0ea6851fc2afe7da1855682db4db43352b0f45536862b5a17ff12795568613a60a50b2d0c7dc42e4a09530ea98554c16a61fb30a19830243d2217c505ec57a866dd61dacb750cd32c15594ea18fff8747c113e099f118785e7af5431ccd3e5056a863ee217250fe985ecc181217c50f4887762f9431ca30e6582f2c11261e62ba50c23c43ffe172d0a1a828d4149217ccb450c7d5c2b4e3078b850c5ffc55e550a18b298234c3ca614d30f998512cea414f218eed85f6c1056152b0ebd8301c48e95b218f1285b8ad64308f10a1a828d414926520b190c30043ffe172d0e9085e543c9a1ed4ba90c5c942e722472b290c2a8c3ffe172d060985f32d24315ed0a2e82352e243082b0eed82752c2430c0114fc8748411a95e219e548d2e2dc431f110f2453886117e33330a268ee4acc43144d0bef51886100e1e2b0b158eee461623bb0b910cc2c47ce152218b9287ffc50ee2f5f2c1097f0415c21f070b2385f1c3e8e365f04c3560862e4a1fff0ac28291c38ce176f04378d97c3ced5fc18b9287c943ffe253f222090904a4821c7d2ee087d143f0e1fa70e67871dc2e9e15cf1b2f577063e4a1fff051f9010413921c6530e087a34172e175f0f2f8717cd1821cceb0e0c517c2e4a1fff0e9a99b04958216770e828dbfacd831de7048b82b9c3f4e68c1045352b06c5820bc72ea0873dac5834cc10e9385b1c3f0e68c1044353306ba8215f70fbb871dc29ee68c11c958f4fad1831dad05518d38474961e6b0eb582dac1056152b059587c6c3af616070b8d8281c3dfa3b9b0b7182df42afa1f990af6879a43eb15d41840087dc42e4a15ad0e5187ffc3a0a17390e6e85e8454be346f0aa68747c135a098b0ac58762c2aa60b530fa9877cc181615d305aa825443c3a09410b0a549062e4a395f0fff509062e4a1fff05a885c1c14ce0be70bb38d97c2b4d44418b9287ffc2a8e09670ed785c7c2fde365f0abb5010611e21fff22c087c343d1a1c8d05cb85d7c3cbe1c5f0e678297c126279812b4085fec140e384b041582cac3d62176b05b58afdc39114581a3408517af30308f10f9288b7ce8020a2b0f7e825ac3ed61f7b15fb854ac39121f5b1faf55a06154679010b7151a062e4a428104a682f1c3bce0b6f0e7b8741474bd42819d7f87bf417fa15351e248a2fc2eee17250e82873746dfe17390bd09fc049e021f870fd398002fe030b3f057385b1c54bd4f018fb882a8c126253010af88245c70fe74010f8d9e404660d5301840087dc468de60010a5485b846fbe177904a88540c7dfe09d2bc80c300411e21f2504218e8fc77362fdf0b038781c120e15070b34820ac14561e2b0595871043cd61ceb0b4d856ec28d60b9b0a758f03c2af22bf7196f876e2e8031dad055188b7c2d26157d05158e92c2bda1d9b0f348bd2ac0031f710b928728c3ffe17390bd08a97c68de154d0ae782cfc295209ad04988df7c2ef2158b0a818fbfe16a608cb0e914dbfe2e4a1739193f4ebfe3e4a1fff0ebd82dec3ef6082b0515854ac3cd6151b0bfd87dac11361e070fad873943a6a08010b9287ffc517e36bf0e8287374179217390bd08c9fc54fe1f01044085804555e346e953fce1fc477d327f8fb88728c3ffe08090b788568c7ddd387f840087dc439021e010e788aabc561e14990b08822cc2aa61cd291dfc23c43e4a3b2f1a378573c167e14a9049887d6457ee21930fcc4dafe11e21f250551857dc3eee1c7704988afdc39121d251dcd85b8a517f392b1e248221c767e09a70b3b853dc7a7d3b3f8e6e8229c132e1c57144f4f4fe6a7e1cdd0a4b4d4fe513e1496929fc5c943ffe0a8705538575c2e6e08371b2f87d5a4c7f0ba10f404e8fe11e21f250fe5858ac1256082b0f15854ac2b361d5b0b03855ac13362ede97efc5de46fbf1f250acd8766c1736082b0515878ac2a360b5b05bd8526c39ca1efd0fac820e43f312edf8abc8831439ca1db90ee68cb7e2c4a1c88916fc7c9415460b5b05bd873942d261efc946fcc344396530df847d82cac3b553f5f8e92873925ebf17250f9287ffc14ca15650a728714c10a60a3f1e2f871f472bf08c7056f87d9c16ee085f0a378d97e3a0a1e8d1d2fc737454bf17250fff82f24413d3c5f847882a8c3ffe2c2f14cf85114388a1dd70bd7825bc3e9e1c6f043787a347d3e1f590a4d878ac17361e7904988565a533f17250fff82f245d3d3e9f8a54890ba5d3f17250fff8dc7c118e0adf0fb382ddc10be146f0e8287a34713f1cdd144fc5c943ffe209f8b9c874d42f423b2e9b8fc517c3ffe1e8d05518efbc3eae15f70abb873dc2b4e1f770e3b85b8c2ff61ffb04038281c10560a2b0f1582cac10d6176b0f8d82bac3b76162b05b58f3bc292e0c010a6c85c44781e1c409df7c7dc42e4a1ca30fff8741439ba2cef040485bc42b4617390e9a8fbbe568a0af304f98554c29a6148b05c587b3413593cef8a548cf3a59df08010b92856b43ffe17390e9a85e84575e346f0494852a44ade3b2f05e38749c2c023e011d2b8aaba4adf1f710e5187ffc2a9a1d7f1880826b42ff61d8b041587d4c3e3615d30a6c87f8412a1346f840087dc439461fff1587852642dc214b31d9782d4c2a9a36d095d7c200439020b5105538259c3bce09170f008f8042ff6082b0f8d8aabc561e26cf0ff085362555f15ad0a54853643fc209510f698274c2aa60b530e998302c11960ba905aa828743a453b2f8400856b46696)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bc9a8e4876b2d7931dad0fe5874aca9c2082b0595875ec3df6147b0efe8528c839208a2b2e4c76b4294608a33ba487b6c3c56177b28e4c77f417fa41c9842e8dfcafd9316310f3c57b2618023f710acc851a4ad9314a10e2059b26154674c93d64c2eec3f76082b0f15875ec3df608070efe82ff4294608a304098e682e9931dad30a4820ac2ff640c90afd877ec3c56152b0bbd8276c6ae140c98a518228c41c277491e01877f2ee931dad0f6a959242da94749a6a483002f6930c0105dd87eec6ee22c70b9a4c3004c292082b0f3585fec69c2694926a4c77ec17f626b10a9582cac13b6166b17985a5263b5a0aa30a5191924114561498ed682b6c3df61ed50b6a8528c11465649858e829742bd9464985c18560c68215a498e3c82ba43ba21e80b924c56b4395234cd385082e6417da368ab624c200411321499057487aa43d0144498f429062479f9584986008306c15b609990f6a85b5429423518bfc4c7f2c3a56082b0595851ec67e157898fe582eec7fc23879334456e263d0a1596b5c4c75ec4c667e88b9c4c2a8c3ffe172d3404877f417fa29c30f7d827ec10560a2b05dd85fec3a7609bb14f48808c2eea0a130fe6506265a523bb8bf44c75ec2ef6082b0f1582eec3db666899e8c830028d1308f10ed682a8c3bfa0bfd1ff087bec13f615fb0efd820ac14561e2b0a95879ac2d361f9b04ad8536c2c761f3b0add825ec2ff617ab0ef58766c3a761e7b0f7585d6c13b672092e048f2a47f723bb912548808c590239810e449942412c61693053e854744f8565098600876b415461fff0b9685b8c165a177d050982ef410ba1c5d0a2e8aa2c38821d6904908d8ac161a15b9055a85fe4e81172098ed685b54721233990a2e85152b8131dad0f0a85ef4d241740991c185dd2a8130c010ed6851a438d22ea8ac04c23a413b1680990b08a5544e6226eaa804c76b42ff608070415878ac3af61fbb17d082ff2afe308010fb885b8413c20958adf8c5c9439460af30fa595ec42f4963f18ad68732c2d961e5305a987ccc109644f1044c85264170e1ce91ca25a7c62d521498a4f8c56b439461fff0af18740cfb417ef18ad68728c3e661cb30f2987d4c2f161ccb0a658798c3a4615230e8182d0c16d962f18a4c85aa4100215ad0a4c8226415521ce90a749ddc289e31d530a598212c293216a923b85c3c6100215ad0a4c82264155216a90b7482ba4eee3786105b655dc616fa1c38b3b8cb1342e4947718ad69118416d95b71840087dc42e4a15ad0e5185ffc3ffe48b12630952c490e209290e948721c394e17011bd987ccc116614b30e598794c2aa60b530fa985f4c3fa61e330e65876cc3c9616f30ac58532c2a461d2305818798c2a861d430b8982c4c396217a50f5685514181215bd0fa487e443cb148718a739dec2e0e30b6d0f318212c16a616cabfd8c298470515fb18ad687a2cff42158abbd8c307cf76157b18b898548acf633f45060451ec610fa0912bdd8c20043ee215ad3cd899f8411324be105ce85b843dc255d10a91536c62e4a1ca30f31830943a8a17a4bcd8c20043ee215ad0e519298416da08990bc587e2c10961e530aa982d4c2e9617330fd985b2c2a461d2305818798c2e261d130ea19c3843dc209e10e808776413d154b18ad6855b43ada15270f0b871b4e1c148b18400856b439461fff31289f8c42ada1ffd06018549c3c2e17ad0e368dfac94c2174b0fa58232c293208990f298554c16a616530fe98734c3a66150b04e985bcc2b1675112e8882b343d021611041082942fc6308010fb885c942b5a1ca30fff98f44150217510468853443c0279d10ba587d2c29961e530aa987d4c2f161ccb05e5874cc3ce61df30a85872cc14161499044c9174410ea1fb50f0e8733416da0ba90f31828542f3a0b9d0ace851e43aaa08a50f968224ac7a308010fb89a7442dc21ee10b009e744aba308cb05a9956828ba31f0317f95e7463a461f0333485a7462b5a779127688794c3e66174b044c8548c173a5e10a768c728c2ca61fd30f0585e2c39967d5129688748ce4a23c2aa968c20042b5a1fff0fa58232c2996155305a987d4c39a6150b04e98562c39660aad0a4c822648ea21e810f748208416da1f030f0e851d47a360a50a3a8c200439461fff0aa082d042f6a14750a5a82c0c5e417d51840087dc42e4a15ad0e5187ffc159a1ccd06048798c104a72510fa58232c2996155305a987d4c3ee616f30e5985e94293208990ba2826a4d4a31ea9303082db2e4a3152304a197842c4a317250e5187ffc136e37b30f99822cc29661cb30f298554c16a61f530e6587dcc2de6158b0a658548c3a460b030a4191c42ef2308010fb885c942b5a1ca30fff85b9413ca099f0a8087eb4cd22174b0fa58232c29961e530aa982d4c3ea61fd30e65874cc2a1616f30e598526417521483043a82ed43d1217b90e6695042cd2317250e5187ffc2a461d2305818520cd1220ba90a4c87ccc116614b30f298554c16a61ccb0fb985bcc2b164710b448c5c9439461fff0a99874cc16661e530aa982d4c39960af304c5823cc8e231e630b8982c4c2f4a0aad056685d12a6231e1d0ad490c462aaa7d118b1087a02ba2308010aa082d0410e97511840087dc42e4a1fff055687ed4176a1d4105d4857442f720c090ba485e92bc231f710b92856b439461fff0e91910443e060b030a4182b3416da178b04258794c16a617730e79850cc2d962f72aa08c302476e61e62a208c56b439461fff0a918748c3e060b0305b685e2c10961e5305a987a2c2d962509055659f86396643e10fa982c0c29961d22a5f0c56b41132446105ce89d2a87c31ca30f99872cc3ca61f530e658532c3cc609430a915e786122209910e205a7862ff608070415878ac10d6162b14458908479816ee19ba2822ca9dc31fff0e9a8d1daadc31e6b1b58855ac16d61e2b059587eec140e74e0a970c281c53d162e18f488302285c31fff0e9a88d2ab9c308f10f358c10469d574e199408a7a2a9c31fcb0e95820ac16561d7b0a3d8ca0417f9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14cb0e918548c3a061e63058985c4c155a17a50ec487b328ff315ad0f0e82874a8c16bf98ad697ec4d5f20899377c9d7e43dd2717905b68d4ac2be575f98400856b4bef21e810b298234c3ca614d30af985d2c289616150a919018416d96ef98ad687fcc14161e530fa985e2c299647a105b65abe63ee217250e5187ffc3e6614b30e59929843ca60b530fa990f84151616f30a6585a8c3a467ef1387cc778c2bc617a505569fde62e921e2cafbcc56b4b6f214990e59929843ea60b9d0a658548ab6f308010ad687aa4168215550bce82db42f161f8b0f298554c2a96174b0bf98748c2a461d950b4187bd493e171798400828042c42312aa0bcc539cf3717e798b92830143a0a4db9058b5d9e62b5a0b550eaa858542be61df30f298554c2f1608b305b685e7411317c798ad687ffcc0f20b530ac5826b4bf721d230a6587d4c39660a0b23d45c1e63e661ff33bac581e62b5a14b3060591ea2bf7315ad0e51828742bc60b550f668202c2aa6148aaddcc7a2c1316158b0f298554c16a6178b0ef98302ca3525d38a6dcc5c942c0a09050a3399ae43f4d79b98400856b4ad7216e50f728747c113e099f3f5cc79543fe61e530e658c1a4669556b9851b9d4e2cd730c01047887c94389a178304988f32429461efb04fd82fec10560a2b0595879ac2c761d9b0e9d859ac69c215710b58876c413621c89055a87104118a39630fba53ce62e4a1fff0bdb85e4c3a0a1cdd2db88decc11660ab30aa98534c3be6160b2e9cc585416a96d398f9287a142e4575398f1f93662aa731f7104c58562c3b16155305a987d4c3a661e730a59949642ba6095115d1826242d120a11058c851e457657a398f15857eab47308010fb882d24152209490afa87a042e16155304a95b0e63ee215890b4487ed2a87308010fb885ffc3ffe16530fe985acc2f660b0b04a587a043d2a1df504fa87f04144208b104568794418121e7d0f698274c17b2155305a982e643a661db30a858792c29661fb50ade8574450e579d98400820542c820874a4ecc5694c3b171d98a5196f24114561d98b92852942d4a306933b88732c2d961e5305a987fcc10967758ad6cc7ffc2ca61d530f2982d4c3d1642d98b65826b4b9b373990f565b366135a1ead0fb88728c3ffe0c2d05168f0a2b1b314a30bba827ec14561d3aa86cc594c11a61e530a6987ccc3fe6144b3bacc56b4a35277a9044c87554b6b3179d05b65ad6610025c992cac95fa4a3321e8b0ac58762c3ca60b530fa98594c181615d33e7487a02b2b3479904005a5663952368aa4acc76b43e3a1c94a8acc7c9439721f0f05548304412a22f450f2c5d9663ee216530ea98794c16a616d30a19825447f921e50a92cc200429660c0b044c858843aa96c598ebd85dec10561e2b0bfd857ecf0b31f8d11a85616610021fd30a198794c16a61f330ff98754c11327d110eaa53e662e4a15c52c0455e6610025c9923ccdf0643d021d53217092e6616a62522b9ccc7dc439462dd10fff50e662c5a0c08beccc305416a95d9985b6830543d014d99b74c8594c3aa61e5305a987a2c2d9651992170870fc60d151998fb88728c3ffe154d0ea6872b2dd3362190e1f97262ed330801394c825446ec609d305a082d4c18160b54b94cc20043c8209410a4c884ac16a95c998fff98264afd251a90bc58212c3ca60b530f45850cc2d963069284ccd46c13596099840087dc439461fff318c855343a9a1cad0ac58762c16a61f5306058574c16aa094104a858c66100217250ad6978642b4a4ee119a585b4c13a652a90eaa8794c16a60c1505a085e2c29660b6d0bce87c62bc330801330c94aa412820b411bb1598661002172504a893b843c8214a50b5294866cee21498b10cc2004a8321e80be0cde064a5d21e530bc58732c9bd15419a9f495fa4387e78198fb887ffca352178b04258cfcc3ca60b530b6987a2c2d96095118348bdaaafd31f710e5187ffc2a9a1d4d0a3f872b4db4251a8a9f4d4ba43ca6178b0e65820fc387e4de98400856b460d24ee119a58274ca5521d5505a985884132a14b305b6878743e315ee98f92828a4511669e114e58a7a417761fbb0415878ac1356156b3f9454ba6100216d30ff99f3a63ca20c210eaa5b3a63e4a08b90e5c8563cd2d2080ea274c56b43ffe165304a98234c3ca615530a6987fcc11161e8b0b458512c135a1ead28d487b3416aa1d550ff282db42d2a1e2ca9b4c2934b2d23bb90fe5858ac3a56082b0f1582cac3df608070a3d9a522b2d37b4939a45a5a610025e690f40922a418221db3119082542bcd314e90b488794460461ed8ab34da024ff921dfd39548a7a2b4d30a4d37545a9a6171a58690bfd9402410561ec316a45f1a62e4a1fff0bc99c6a42f4a29dd0bc5591a6289a3bb90f6a5e1a640a60adaac34c2e34ff922351143a9d382a0d31d2b168091ca280d308010eaa82d542c4208150f405dea62b5a1f330ff991ea629321e1d05aa56ea610021f25045c872e42b1e080f227898bc416a61f3304e982ecc3ca61e5124548594cb35316910f405a6a6cd927b491f8a5c6a6426a15aca8d4d52a42b5961a98b9287ffc2f4a36b304d65baa6777266c8a754c7bec17f6082b059591aa63cd6166b1bc556aa62b8608a313f98cc8ae5533a2314e154aa62b5a16d304e98794c16a6178b060582d54a95314dd0bae82db2895315ad0b548526417da1658a454c2aa418220a58a854c53a43d0160a9852687e5a81533ca92a945fca6180208f11cd58d9a43aa215513cf0872228e531fcb0b15820ac3c561d7b04038a7a2a6537f8919f8820ac2ff629e90bbd878ac2c3655299fb8950242b3145298600876b43af60b7b0bbd820ac14561e2b0fe5877ac2c3630791fb885664bc424a290af685da43cba15c10e6a528a618020915053495b2439a942298600889d43b595c298600876b43af6177b0415878ac3f960bbb0f6d87b542daa09150a8a857b43f2a1c40bfe4deb2415455fc9843e8e682df93231b0f4053f2612a20c1105088c5cacf9308b704db99dc46f65) (ReplayFast.packedGroup 6 0x56690bcb50f562cde3cfcbeeac5c9415461fff04a682b8c178e1de7059b82dbc163e0a7f05bf85d8c96aa1e5f0e9a9ad64291a09bf33aa82ff43bfa1ebd2baa85c3cd1aa082b0f7d8528c114617830ae18773c115e09050e548d334da8a0b530f5982ecc1732368ab46ac76b43e760bbb1688827ec14561d3b3daa876b4123a151d14c155d5638fa16deb3aac75ec942a177abdaac57b410ba145d114a52d5618021f250ed69ae243bfa5789041582b6c3df661490f6a85b54294608a30bdd821ec162a145d0bc1828ac2a561c41042d855ec2df6099b0a50822842f2a177d0411856e4144a15f8b92ac3004154217a13fca8797c14ae6b890efe95e241056086b056d87bec3daa16d50a5182c542aea1c4104508be4aff2b4f9533648f3f4172d4f95847882a8c108a14450e8487d8cc9295b95847882a8c8d2a0b4d046685d8c39ee6d95274a97452db2b16df274a83004f92a0bfd0efe85ef4b52a0bbb04158306c3fb61efb0acc8b30c15821f150e1a53a5649160a56bb4ac719cacd21f66b34ac565cf52946958b379ea56acd208dead4ac76b47fc24a958af6877ec38ba152b0f0d82662f92b1d7b0bbd820ac3c560bbb057d96452c92b0c010ed6821bc862a46890efe82eec2f76082b051582b6c3df6085b0b7d87b542daa08a3058a85174388217950a5082284d42953158e39825cc7fb94315b4049fa2410dd5d1593a18528c11465e1505dd820ac3af637430efe564563b5a161b0afd8266411462d11161a8597410455e15ade48c0e469714e158fe5874ac10560b2b0ebd87bec28f627d4b50ac57e410454a158415878ac177615fb168850856100215ad28d48d82c29326a51044c5505657e20aa2b20ac300411e216d10a538c71410cd48158e9a9ad62e02b08f1055182d343e9a1dcf0bc196362dfcb1dad0551872f43b7e1caf0b7e8570c2ef67a39045152f962e4a15ad0b228a934ebca67710e7498bc42fda0b6cbaf2c5c94699a1ca90b22826e42f4a0879107982bcae3cb1f250f42969a2c3cb0b2b0a2d50796109608cb38d48748addcb162b12058fb2aedcb2945334455b9618023ee1047851b961342263ebd72d239416d95ae58e5187ffc2ca61d530f2982d4c39e6088b0f4585d2c2d961d230a918740c3e061e633a8282c4c155948e58ad68728c39d209430f4e8b8a4cb421de3058185c0c2bc60a110fe882e22f6cb084b38d4913c2d6cb1f710b92856b4394644f12fd89abe4e1e27bb105a992f8429e616f30e4585b2c16da71a50bc587e2c2f4a1e530aa985d2cb7e21d230f31936c42e9249f0b332c2004f8d253850508829442d2216d9245487a02c4cb50990fff5099689e20b530a198a744a8ca52c531785519611ba4c612f225119614621e48bc32c72243e421ec8b432c79c42df21578b832c24c4dd0950658515820ec286940658fb882d243c595fa5ac5285c92df4b1699053c857e2ef4b472918e59ce94105609ab0ebd9fca47e2629e8b9d2c79ac2ff67f29186f8a7a2fb4b08c10eb4576962e4a1fff0ea2855143d9a6ea0b2d2c5c0ca54945a58f92821f4c58959a58f92853142b061578b8d2c5c9439461d450aa28798c3d9a5044b752c20ac3c560c1b0b158922c133146a5aa9294ca2f54b08f10f928739417f272a584628c102a54b08833152c798c12860b6cbe52c56b43eba1d5d05b6532962e4a1fff04659029416a61dc913dc562962b8a482527e28232c53a20b5313dc502963ee217250ba58232c3ca60b530fe985bcc53a223e0bd92c57042ed15b258fed9149410754b2585a18548ae64b08f1055187a4c2d920b24be92c23c410920890b692c30042e421e210f4c554963b5a1ddd2f125149610560a2b05bd82eec2ff63e012892c76b42bfa0bfd0fce97896387a15ecb712c2eec3f76147b0415878ac165609ab0ab5874ac63967f28b912c728c3e661cb30f2987d4c399614cb0e918548c3a8617430f318740c94c158258f9295514154548258ad68728c3a461523044185c0c3a861743383853f162b5a1fd30a198794c16a6174b04258748c2a4608830ba182db2c78b08010fb885d4411a21da70fd3872a42932270d0fdc517162b5a1ca30f9e852f4b58a1f0eb8e2c2e7416d951c5846085de2c38b1f710e5187ffc185a0a2d1d2453b1665be1ce4bb62c20042ca617b30f40853a42bb15ac585e78e08cd2b26ee10a4c54b16bf626af8b162c5314773542c58ad6913c4898a54c505b69bc14175154c5840094c442b5944c584008f22c3d526060b462c24c43e4a0a530bc1871343eea153b0e9d82cec2e76082b0515854ac1656169b0a35827ec2fd6179b0ab887c8c3ad21d7904fc876e2da8b084b28d4913c2ea8b16450bd25551628a61f930b71515163e4a1ce50abc87be43b7149458fb887ffc2a921d490ba492c1415595e45a9029a7c2dc8b1dad055185ef410fa2132b322c7dc4394644f131789e21416a61f3304598d0f417661e530aa98278c2ab214730f3985a244a5544458478879ac2d361f9b0e44856e4748d50458fb887ffc2f16084b0f2982d4c3d16143321cc82ab2cf0b1f710b9294e14a35244f1317882d4cc90953858fb885c942f16084b0f2982d4c39e6143311f05561616a6084b28d4516163e226e2118198536410624958b8c2c23c415461fff0b96859243c2617ccb742cd3843ce14e858f1582c6c2f315685840d8216c795615f8bd42c5c942b8a08e90bd299dc411321cf32142cd4aca3517c85b17885914cee16c858ae2823a4cee20898aa42c2b34171164858a198f784cee178858fb885c94394644f131f882d4c3cc614330b7987f14cf616f058400856b439660a0b044c852642f3a0b410aaa5ac16a0d25ee8a582c7dc42e4a1ca30fff87cb4159a1ccd1111830229a0b2fd90b925d4163ee217250e518798c3d9a17130ec485e92920b08010ad687374b6e26bf923fc94814293208990b0e856a43a46174b0a658794c3ea61653050590c42a40b1f710b928728c3ffe1f330459852cc39661e530aa982d4c3ea61ccb0a4585bcc2b16))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1104c78794c5b460bc504de8798ade3b17253b0e852942b8a17c5358e8743c9d5a1ff6b58ec72a4cc8a6784b98ec23c42e4a1f25055187d14158a1cc50adc85b8c3912611d048f8713c139e761d0ae285cbc2d625684b08ec2b0c125a1eb10f91855c42cea150cbb0ec2004450667710a4c822643d5250a8b50ec5c943e4a1ce504e299db42b72636d16119bdb4d7da17570a3b821dc38ee164533f685b4c2ba61e530fa98732c3de630690bd28281414ee15c30ed885fe2cfdb1e510f488a462f7db17251b4187ffad7db172536f6967b4141e2263046785914120a5218b6f6c20042e4a15ad0a948235c39ae09051526567b611e20aa30fff85cb4d5da1c890518855c4b25a1db10ee685734164a0a7d0b4987cd42bf95aedb07685c92d5db0c01047885c943e4a0aa30e9287ac42d9216250e6485b8c2ae209833526878c438821d211d8887af4feda60ed8b0282414169d7f6d85679a8d43c1d6f6d847b854dc123e5b6d0e2759db62f06093122a287c8ab6db172504e782414c6da7c850e8758db618027a350e2082da412421f590ab8871f414623a02a2b6c23c43e4a0aa33736873942a4a09250b71872243b9a5e6d8518964b2dcdb0c01047887c9415461fa51019871043e8214c10ab8991b4156a1f7505ba82c8c18262dc30b718722416fa2caab236c23c43e4a0aa3344687ac43b6217990e44824642d8a57710b7157eb6180217250f928587c3eee1e37042b874fc396a34e1185185ce4ed5a0a450fd291b34e30a15b90f6782414835a570d10198543c38826a350ba0853043d7a30330a6f506b62e4a144f27569b214165d4ead8ed895a12ed5b0c010f9282a8c39ca09c52856912b438821f410460855c43d621db10592876e412c60ac30f3c8590c3e4544ad8600856c43a42090d0e868570ce64950ad847885c943e4a0aa30a9282494144a16e30e44876e4165e160526468300411e21ecf38968543c78d6652d0ab8964b412420a49169587102ca5b08f10418821244245592d86008e8cc3c91492d85e691612e25b17250b2299dc4e1e1412db81682eec3f76147b0415878ac16561efb0403874ac294617df0b928ecd44ec229c30bc1823dc2a6e1457048f87af4139e6275048285ce4d46a1d0f0e3e8ac2ae05b5ff5201687f7ac05b614d0f9a500b64caa1f971a709b164b31a6b8d11a887bec13f615fb05fd8d11410560a2b0f1582cac5116151b0b4d8776c3e76097b0e8385aac3ed61deb044d8766c3cb6083b0e9d871ec3c0e175b051d859ac3f3209d52e669d0342fbd46cd847887c9415461fa5046285314a61a1c890b7187ac455a15ccd847887c943b5a0aa30fff85cb42fbe42750f9a9c934c29a1fa52ea687bf44046434d146685b8c2efa09cd0b6287b0c28ba2a8b0e44822443d621e350e86829d42ae1434d86008230412d15d4d8ed682a8ca82a161305ea85ef43baa0a310b71857b42ae20b750406880e2c29b08f10f9282a8c39ca6a4d0b7185a4c3a4a1efd0e4482f542faa4464b526c2734130647b0b926c7c943b5a0aa30e3e87bf4f09a1ce50fac9e8d42d260b690bb685df2f09b08f10f92876b415460ac50e6285b8c39120ac30549855f4519a1eb10af6875643e3a150d1ce9855c2d71b17fb0ffd820ac1456086b0f7d855ec614614a304518a22cb7921ec305618f1846329598db0c685fec10561efb168885f7ac31b23510f7d827ec2bf634450415828ac3c56288b0f558546c39361ddb0e83877ac10761c7b0f0385d6c1476748d0bef53236186259a4ba46c7ffc2e5a4275344687cd42f324d0cb446c23c43e4a0aa32b8687e942a4a09250b71872241306147d18c255c3611e21f25055187394398a0ac50e448b3cc2dc5530d847887c9415461ce504628531476554d0d860087c943b5a0aa32b0687df440464c0d0ebe82df42bda16e30b8a85314139a089d181982b0412d1560d8f92876b415461efd0bde821f42bda16e30f618549413262dab1601824b43b214c0d9329876b2e81b1f250bc18f2cc126266b90fd28e98ad01b165304698794c29a61f330a25946a411315ff58fe5858ac7992082b0f15874fc3df6080711a856fd62a7a7f74b5fac30043b5a09990acc82fa43bd23868befac20043ee216530fe99bf22ebeb1f250ed69bbd4f5ea0a290fb08d114642609990acc8ebd483eb14a304518597455716ef5bfe489954d8b234e10efe8d4c4b1e97af5ae7a87eec28f61e2b0595855ac3a5634e112458ebd2b9eb2655362c8d384b1ea1fcb1a98820ac78c21efcac7ac922c6146344504358a244f0b160f592458d38449f97f758fef85f7c3f2e3cc91d9a8922c4d2967758b9a9b894ef497b758b92856b42ffe1fff0b6987b4c13a615d329548794c2aa60b530fa987f942f161d330ed98792c29660c0b0ec582db4a3521d5504d685e74399a08990f8c856f4394a09052bf882ea2b4eb1ccb0b658794c16a6084b383c589d651162b48a13ad385417225b950e8c931d611e21725055187ffc17921739392a92f54ee6a094d05a687d34119a0bc70ef382cdc16de0b1f053f82dfcab6a7db50f2f874d482f2148d04df99d54aeaa0bfcbedac5b7c38fa3b1b0f0a9419416f555b58b87932d43cbe16df060087854956a082b05dd91ad416f60a2b0b55820ec3a761c3505ba85d04fa4946b585fe877f4b81238791ff052ad618020adb0fed854ecc2421c3505ba8730438814cb58b9287ffc3a6a41790a46826fcceaa0bfd0efe87af4d1aa082b0f7d8528c2f061dcf04829a8d2ee6b7695047882a8c3ffe78350e9a9ea542b0a1f850a2287114148e09d705d785dbc29de09ef0f048f71482f266950a46881d4638a1d6f33aa82ff43bfa1ebd1efe9a8d4181e1c7d3d1a8b80c6bfa3a02bd1ac30042e8222aab51ac5c94da8a16450e5482d4c13a61eb305d985bcc2d961e511b458c1a4598a0b98bc1adc0d47772086f2b348217ae06b7a9504788742410de7bd5041582eec8d121f7b0a95827ac3eb624a8bdeac5bac3ab624a8b5eac5e5438814bd5beea90f542b2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b105e18bcaa88c71f25055185314118a16e305e197382a0c717250fff8764c172614a50b5285694ee064fc8abd1c7134dd0567a38f928289475157ba3b66c87ffab7471d350fff5ae8e2b8a2282a5d1c7ffc2da615d30f2987d4c3fa61ccb0ec59b3629b471cf5198d8b4443bf6152b0f0d9268ce3462742a4d1d868ce3470aa12cfe8517ac347159904cc954a4d7ea42291961820042e4a0b970b4b87a5c392e1f170ecb9b774152e1ea10ed0828142c8a15c51f455328e3ffe0a8d05cb5528e3e4a1fff0a2f82a34291a1e8d3a1191f0ca04617253741821fcb646321315a48f84c9d066bf50b47824e43a9d5b238b9287c943ec2248b0e30875843f960c2b0b15874ac167215390415828ac3c560b2b0b478753c1556086b0bb58596c3ab61fdb0e1d854ec3af614fb0b03855ac17b608070a3d9bb9469c26c2332c1871f46aa609d50fd29b90ad8471fff0b9687cd2e8471f2505298f80410fe16bf04038dad43c56162b12455408e3a7e16bf2011d680cff876e032e0182594d2054fc38a3d8ad2416561d2b124551f0e97866e830bdb85e7ca7854bc38e9f9d7d42d7d53c3b74182f7cceea7543052285c9410fe0bdf28e18ad247c2632132741954a42d1e164505175470e2e4a1f250ed68922c38c21d610fe5830ac2c56092b0e95941a410560a2b0f15854ac16560aab043585dac2cb61d5b0fed854ec3af614fb0b038216c2ab61cdb045d855ec2ad60bdb04038266c28f609d51a709960c39ca0a2f0adc9950c2c8a168f0e3e87bf46aa622df106885df4164a7325042e8c64aea8752432d01854faca871f250ed8855c4146256e50b1287394dc860bf91fa985f0c3f863194b721c7c943b5a0aa30e728fd4c3dfa0b7d0ebe85b8c2bda171514e95490e1002172515a48f3f410fe3e131ccd8c84c9d066bf52a94826642d1e1d4f0517908a4135e15c505029dc0c4506570327c1c76843d421e80abc1c20043ffe53830b818f3e42d9a39ed052085f42a7071f710e518798c3d9a1d430a788562415f227130a585960e3e4a0aa322d2824c4796616e30fd28749445be56e50bea8dd42bd070ac514515ba0eb4063cfca741cad2464263e131a5c59a0edc065c02a341c713479f97a838fc69d7d2b5071f710fff85b4c2ba677030f2987d4c3fa61d8b060485d243d597483856c82e62a907173535825920e2b5a71a91239907942a4608990b0e9c712a10715ad0a4c82264d89209a934ae5bc0e766a2d10a781cd32c4ba57703a37e85c92ae07080104a887944182259a8ad81c7c9474964d031d0885fec140e082b05958756c16d6244aa681c7c943df615fb0415878ac3cd6175b12255a40e3e4a1c651a708e92c4ca961038ed68528c11460b831fd05b80e10d6166b041582cac177617fb05fd88d42b407248b0fe5858ac3a56082b0f1582cac3af6380aae01cd11416e215b113c88b54446a164038400823a42d223eb2ac01c30043e8208c10ab8879e43b621db8a001c5a443d227df4affec7c94126208c529fe94bf417761fbb0415878ac10d61d5b0ab58f2caa7fb08f11d9a8de244caa26d10ab85b7f63e4a3a4b297e8b4444caa15fb1a7088d4ab3fb1fff054685234158e62fca8fec570c3b620bf8a0fec5c942b8a7a85047499dc460d208992ac285b2a8dfb16d30ae98794c3ea61ccb0f7988132a5fb34290ed658bf63ee217250e519b7742a9a1d4d0e9b8747c13e209a305d18715c167e1ebf207e853dc2e724f7ca07ec54f4766a3cc9132a983d29efb17250f92874641722757d2dde824142c0a15cf0f9785e0c2b861db13c5e87c8c38ca4d7d8b12928f2eafb1dad363e820f413ba15ed05dd85eec3f76087b0a3d8ad2410560a2b0f15854ac1656086b0bb58756c2a761607040d82a6c160e156b058d8201c12761d2b1a70915b2d8fb3b3516889b1644caa1efb04fd857ec69c2082b0515878ac3d56151b0e4d8776c2ff61d070ef5820ec38f61e070bad828ece9195bbd840085c943ffe0a4f265e8557429ba51a91d9a8b4442f16144b1bc4899543df609fb0afd8794c29a634e10415828ac3c5616d30b3987a2c2a9608d30b4d8766c2eb609510f2885ab41506740d0b4885a942b9e1e810f548590438f14cbd8b92924f4f17a1f2f225ec5714e87978bd8ae1876c4867a1efb04fd857ec17f633230415828ac3c560b2b0fe5879ac2d361f9b0b1d874ec2eb6166b1a7082fe4eb3a15b8a19ec76b43e4608a30ec1827742bda17bb15a4828ac1036085b1e5587fe2927b1f250ed68271438ca743d0f97858942b861db1251e9bd743e4608a304038760c13ba33aaa51ec23c43df60bfb041582cac3cd6166b0e44828c42ae1743d847482264d01a1f330a5982acc3ca60b530a6985f4c2d6617b30ab982d2c13a6160b0400856b412a21e510b4887a0429620c1104a082be43b320955046182674b0116ddd8ed696fd4825a155d041e827742bda0bbb0bdd87eec10f6147b0415828ac3c56152b0595821ac2ed615eb0f8d8566c3ab61fdb0e1d854ec3d76167b0ebd853ec3df6160705758206c1536085b0aad822ec160e156b058d82f6c100e099b049d874acbf5a425d0fcb5bd763e4a0aa30f128570c2dc609830f915ed763ee217250ae2823a4caba761d0f99879143ca61fd331708fad29abb172505e287714c2b9655d8ad69b1241132360b34aec234c2dd214d30a2582db2c2bb1f710fff87ccc29661e5305a987f4c151609d30ac58302412a215890f1685ab2e4bb0a110f28875241811425d847885c943e4a0aa31a708ad24c4ea456d0fcc8f2acd43a0a450fd29d6742b72679d161182b14398a16e30e44984742e7208f6b3cec5c942eee439d26ce854dc29ae67c92756857142dad439d8b9282414b5da4ead04e753676e63a519cbacec30042f0609311e59855c4156a09210fba853043881519d8adc95a74141e0b8f048f8233c9d5a34cd0f1755a762e4a629d04e787a3c2fee4ead317882d3c2b8a6770b14ec5c9439466f1d15318713c17ee14991bb193ab4c7e26a350f9999dc41822) (ReplayFast.packedGroup 6 0x1fd6b065d3d2c172d40cb8b37850fcd6955f4b85fe8d88c2c694f4bb0f990fcaee971fff0b698574c3ca61f530ec58f86ad697534b39a552d2e133e7e4ab9a5c78fce895534b840087c9414a63e010bfd8201c10561e2b060d858ac3f76494b0b4092bcc3fad494b8ad69052c2ada4af305af5052ebc967e4ba36982fbabc971725257987d7c172e248b1fb88566469726bf52a94908a42c1e178f0e67854bcae0616450a8285714f7d9744b851b9da2c3f2e08e10fff95e2c2da615d30f2987d4c3b1609ad0f568cfac2fbe144d1a5a8a612af171e51046f82cd4f0d2506928c59c794e316090f0bef854fcfe661fd3041995c4c3ca61553115c87a2c2d1650932cc98544c80c9718b8f0a991a2a3173b1b0ebd85dec10561e2b05dd8586cbc41768bad4592e8c28be400b2a0587e5ab5171e5104a887e5c10021f710ad685ffccc1608590a2f9002c9dc2540b0a9f9864c16a61d0b0f859f02cb3261e8b04c58794c2aa6094b0e659000c39a61e4b0ee59b42c14020c210fe0858443caa35290ac487fb4393a1dbd22055b42e10021f710ad685ffc3d027df504a08590416921d490f2a82a7416da097d0bf687ffcf3b214750b7a9ea82ac17740b0f925982ef416400b0a2f5e82e2a7e540b04879fccc3fa61e530f459664cf81757a30bef5702e3e4a1685054282d5ae8171f8d20115502e2a7e7a830fef5102e39461fff0efa82fd4136a0c2d26828798ac01757a30f1b5002e2e4a1fff0bc990b84669678b3051b94fcacfe71f250bd487d14548e082b0fe5879ac7f4d53f3b0f9878fc87e71fff3e52932cc9dc20b5529748274c2ba61e5305a987d4c169608cb0ec597bcc3d5961f38ad6871b4175a7372af79c5c942b5a1ca305b698e4c143a162320d98748ab5e71e730aa987d2a95e71f250ac985d9414a63e0121708cd2c2ff608070415878ac11560c1b0b1587eecaa4a78b320798d2e449161f96a079c56b4dce61c6d0b3682eb4e6e60b5712459afd42b3255291fb8908a4fd6573738b92856b439461fff0eae93b843aaa6a930f698274c2ba61d9d0aa982d4c3ea61d4b04658762c2c46152304d68578c59956e73860085c942b5a1dad28398922c16ae15570f8b82db499667ca50ef682f049dc20b550af68538413a60a1d046082d4c2d3208cb0ff48748c3c0a1e96a839c20042e4a15ad0e5187ffcd7ea15992a948fdc429521f6921148c90cfd666ab30b8082db4f94a4ee105aa94ba4c72609d30ae9828743ca60b530fa982d2c11961d8b0b118748c3d5a41b385898e2e2fd67172504d7828bc2f6e168f0ea7857142c8a0a053df695c0ad567172526598235c29ae16d70e6b857143c0a16453d99532ce100215ad0f4082db4f94a7d98bc59c5e2c10961e5305a987a2c28666264b059c7c3cca66164ebf99c7dc412a22fc904008794412a20a91060887a02f66717250fff85e94c3521cf30f79827cc3ca61f530a6987f4c2ba60b8b1f3487ab2ca6717253b2c95c0c2da61ed30f298554cb5421db310c2504ce2e4a5513057b578cea4b20a9105a98274c3ca15633840087c942b5a1ca30bff878e43eca08e50eb29df4c3cda096d0f9e822f4297a1c630531823fc157208b90e5c82bdc2c9e1f0f3b2c94564ae061e810b6985a443ca676c4bbe9c7c942ffe53d30f148575c2fae1eb7055c9ad643ead53d38f929d34c157255d30e518598c3a6e1d1f25c95574e3ee217250e5199b4c3b0a0b850bc287b5c2b5e16f10f788568c2f4616773674943642b4a44e8b369d2b4c8da708010ad685b943dca7eb8a569d334cad721756a969c7ccc296642d38f2982d4c3fa66cd38ac59899299a76b590bbb5d34e2e4a1f250bff87ffc13fe09270b0b85adc15de16ef0b4f87a7c3cfe097f0a7f8255cd6b21ef70f9c852e4129e148f3b2c95c0ca0c616d30f698274c2ba64ba319a58794c2aa60b530fa982efc3fa6178b0a458232c3b1609ad0f568533467d6082d0a5f976943b1a57933029857fc2a0a7ca50f0287f3c16aa1d550557824c42fca0a950ed8855c410d6146b0415828ac3e761d3b0586853d43c8615030b115814ebf2647931e648922abf271dad0e4c85f742c7a30f4abc9cdf24b5056793a4ec85c928f271f8d33415ee4e2b32540904cc5ae4e2e6a7f28a5c9dad6429ed73938551856347ec163938400856b4bd26619305aa8755416a616950f4a8754c10965d98acc9c7ffc135a1ead0e6682b34c38961938a198562c2d967ba2af49c7fcc18161e5305a987f4c3996158b3dd15ea4e3aa629012d6c5aa4e10025c9305aa85e2c102a1e53297487a02b92708010ad682d543aaa08150ff287a04132a0b6cac49c5cd4dc4a5524a449c7fa42bd97093bed283002a1270aa305dd87eec10561e2b0ebd8201c6b020bfcab89c7ffc3fa61c330f298534c3d1609cb183487ab2a62708f10564823242e197d13860d8ec642c356d138f9287d142f521f58aa89c5ce482f1651384fd89b142ef17913854e82db2b2271fbb27428f40a9227318b0fff5c44e822617fb37528201a822708f10f9282a8cadc608e11245871843ac21fcb0615858ac1256082b0515878ac2a560aab0bb5857ac18361d5b0e1d854ec3af61607042d855ec2ad6099b049d85a6469c25de30fd2828943c4a16250b71872243b9a0a310f2494f8c392245a51d1a85da2a7c71fff0b969bb943e221f34aef1c7c9439ca79e338f18ac0416b20ac511835e78e11e21f2504628c104df4971e38ed6856e42ed215f90b8e87c7414e21db10a388cf32adc70c010f92876b413320c1b050d8586c3c36082b0515878ac2a561fcb0f35858ec1776172b0fb5874ec2eb60a3b0bbd829ac69c233750a2687634156a5b630e729058c84c615ed0e34829a46faa25e2adb1c300411e21f25055187ffc2e5a1fa50f12858942dc61c890ee6828c4dd0a1e4904d887104162216c1047a8204c3e6a5124a0b1c7c943b5a1ce52131857b4ccc6706512f15998e180208f10b58826c438e21c890e2087124112a1dc0a131c23c43e4a0aa322318978c4956))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8d0a4682a342f3e161f0f4294bf413ba17bb043d8ad241456152b04cd874d4c5fa14650e5c822e4a33a16450507555ee5a222e3339c9515ee5d1608a2bcbdc2cd42dbd597b8b9287ffc3c8a5484b8bdc7c942f061c850a51505ee124617ed0a91579ee2b5a178b3c898782c116a38a0b33dc56b43946154305a19a9ee3cc61d0305b65c9ee2b5a65a50e51589ee39ca1f25055185de43cf208432d90876e2a8f71dad0fee878f42bd9787b8e5187ffc135a35090f565c1ee287a0afd0a7e873f42bba5ea0afddcf8042ff608070415878ac18361fbb2a945eeee3ffe5bbb8e9a8517ad7770b3504ef52eee180215710bb8856c4eb76082b04558566ca38a1ce0baddc30043f96169b0e2085304b0061d9b0bcd828ac165609fb0b9d87c8c141a1f74b75dc7c9438ca34e12681879ac2ad6082b0f158566c3d36583ab95dc56e4a3f952bb8ab8828c4888a082b045587becc2754cbb8b9287c943b5a0aa33e2d872f4157a16bd0b138285c3eda14ed0f7f8795c117e1dbf04ef8294c3d0a43db0415822ac10d6176b0af587c6c2b361d7b0f7d87bf42aba723b0522825943f4a613b0e5785814c6366a9b0be787d14eeb6088eb09dc30043b6215c319ba855c43e461e310b3a873843a4215210e8687fe4c3ca14bab91dc5c94c076156b0f1587a6cb07617cf048297c6c111e08d91f0185c4416d1583b849885e0c3e4615790ae1876e2c0770c0104788d38447725bdb0ad887ac428e21ce10e4485d0460a55bdb8ab8824c4b33617cf2d7698c6c8ab543db8fe5879ac3fd61c9b0b4d87e6c69c2575b049885e0ca5b64edb0abc876e43b6215c30ab887c8c2cd60b2b05fd53b6e11e21d9b05cd828ac3c56146b047588ee42ae25c1b136854b6e11e217250f92829143e8a08c5044787224a0c61eb10ab8871ac2cd61e2b059585dec17f61efd0f91855742b861caf0b029dd6ee63670f0abadc5c943e4a17cf0adc82414c636455b052287e94a3fa1caf354d9ea142aba1e4f1e7e8ea2c12321c38a2add456cbe366a9b0447872bc3b62639aa8adc5574a3521efd0bc58212c28960b7b0f2982d4c29a60a2b0b69850cc11a6089b04a89fccc3fc208d904475f16e3f2e5c5b860087c94f0b61f810f938294c88b71e852cfe5e16e180208f10f92854fc14a61e8536ee8734415a215810bc08279c2dce6b9b0eb887384f73708ab39cd986aad737086b37019ce6e10560bbb297e58e6e11e21f252ccd855c428d61c6b0515878ac3ed6175b15fb93b12b3370c01047887c9414621e310e448589439ca1d5b0bad820ac3c561fcb12f1871ac3882152119dc5aa6e9936655ca54dc79ac2ad60b6b0415878ac16561d7b0fdd94b82993717250fff87ccc116614b326ae8794c2aa60b5333b88522c2b161e4504a293c0abe371f710b928591489e21ca905a9852646ec609d30a199c974cee1731ba6ae99dc2a63748150fff58c6e100217250ad687ffc294a16a5183499dc445061ccb0b6587b2c3ca60b530fa9854cc3fe6084b36a290854a3521499044c90b14295a4a1b05a0856a4b6b20954a50dc20042b5a1e8105d4858843c3a0954ae0dc5734bcd96c1b8fb885c94ccca08a50aa2830243d220a5106089b9aa903742652a329ad92a0371fff0b4696dc2803715ad040e912a4e9061718a7f5c54d4f9d577eb8600876b4b5d6159904cc8f624ebd6082b0fe587facd7ea42290e20854642b821e5d056a5d7ae3e4a086b0a9d87aec2ee234e1041485f242ad656e50f15878ec5d297eeb849896bacaa521fcb0b15820ac3c56086b0ab590baab5d70c1b0f0d820ac2a561e6b053590bae69c21770be75c287cd9d55ceb859a8517ad9d72ae92fb5533ae3f7623491d7a553ae1836161b0f0d820ac3c56152b05dd85fec2ef61dfb10708a82c3df95f6b846f85cd4146e78b30a2f958ccaf32177722b587c949ad6436b0fdb8294cfad5436ba5799f5ae6696234b31e5924aa9ad7153d0a9f5d5ae2b8a7544aab5c20647ee1656bbc59915ae6696234b27a5565ae10fa38930b7e525ae2dc6087d0b7e545ae3e4a1e852965505ae2a861e62bf35c7ffc3a6a46d2b735c20043d0216110a74911aaccd715ad0e518594c3aa608d30f2982d4c29a6174b0b658512ce3521d230a9187c0c160662a4b235c7c0c16d9446b8b8c87b6438b214593b8182942e0d71f250bb28f8042ff608070415878ac2c565848bbd5c30043b5a1c4111819b492f7571f253c34875949e554bab8f92872142f0642750a5187994ca255dab8b2985d4c45061e530fa987ccc2ce670a105398cdcad35766ab0600526aee9c21dfd05be9424ac35708ab2055872aafd5717770e1f8213c121e16cf1a66874bacd5716d50f6a85e5449315aab8e479d9642a9d4aabbc5994b4cc796792b05a9964aaf95716db0515820ec3a761cfb2a55cb6cc286964ab856d8276c1056152b0fe582eec3bf63bb91f8a997228157082b0a9582eec3bf62d10a795c2b6c7c463e78ab95c7ffc111a1456a395c7ffc13ce088d0b735acae77725c28a595c7c9411721cb93e9558cae3ee27dcb0fff5f4ae2b5a1ca30f9e822f4297a60b2aa95c2a5cae061c96a295c513453f1792b8a199b34ab25717250e829920a9257166f3895d58ac166a093f0e7382b1c143e163729e59b0ac28bd562b849f858dc143e143f3c34941a4f0564c2b05638517cd6b26c2b0e739d32ad85741790bbb530ae164e151705af94f2c82f209f6bc15c5c9438aa1f9727e582c9c2a2e69cb38f2827dc3bfe1d051bf553f2e158e1ce734e59c794e31617250bbb854fc2fbe1d053ce554f2e3a3274cab1e5c5d2c85a608cabee5c5b4c2ba61e530fa987f4c3b1609ad1f7587ab2f39771a92db85672ee44a5082b4e5c74643e4a5ecb20e59872e150a1f96a0e5c59bce8957ecb859a871babd9715ad0e5187ff4100609ef0bd6871b4d9967ccb0eff90b2c2aae52cbb8f282934d79142cb859a8577af99721b921698e6e2d9971f2505428555ae9971f250e1f92d2c81960a852e059432cc196400b05af5432e8016) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20750abc94bf47c46159abfabd4c6c832e1f0d0b9f824c42f061774b3abc7c34b52d4757860087c943ffe555704c08211c3e8e1d69298d874d4832e59fd0f6387994a4ad55579a708517c8aaf17250f9287ffca6361d3520cb9625c291a6ddd0b02851943cca665705a79caec139d6657b6d39c24c795652570597874fc2b862634a92bc24c42f061778a12bc7c943ffe0b470eb387c7c299e17ef298d9065c3e1a148d0f0f9f45c2a3e09650fb29baea80af61ab0e705fe5e2e4a0aa336cb9f45c832e47e70bf78581411aa092f056d8276c1056152b0bfd877ec11465be70a515b65e3e4a1c6504b287d942f9208291a709485c3cd617ef041590f9aa32f531b0f869985a832f67e70fff5fa5e151a145eaf4bc3004799243d504989879c975566978ae1876c4dc0652baad4bd4c6c28bd6a978f9287d94953634e0a94bc2a8c3f96162b0415878ac3af6080724b55d25e3e4a14e52b708d382892f32813fd89b69ab12f631b36a282d4c13a614330b798722c2b165916af8bcb1d43e496f178fb88728c3ffe7ba3295387ab28e2f676d0fd29d672b62f0c0104788210428821cd1056895b9c2ae17d178600876b42bca0be50ec0823b4d18a1e1ea28bc5e0c12624bbaac8bc7dc42e4a1fff298d874d4151a09510f288284418120b490ea48d5142d5966178fff9e79ca6360a8d0b9f5a85e3ffe641533f385b9aa42f08f10ed682a8c3ffe1c8926819af9c74960b6b04518528ce2f60b2b05c18281c42c616e30e619df9c2bda151f0f0f82234a63577e78fff824dccfcf0a8d298d51f9e8ece163731f356f9e2b063edcb5f3c7c94298a158326818982ac7cf0a1f3ef350f9e15b608d4bef3db79c2a7d5de7859a941a2dbcf1f250f428294c287e59e6b2f3daf24d6561dfcbcf3c24c4e02959e78563859bce3cd49e78ae199c9ae3cf41e70a2f5479e11621f48b0f3c2304546541e7849e82934e5ce76e70e8b94b9aedcf1ce7287355b9e10d6166b041582cac177617fb05fd9a522e5cf6bbb25c354b9e180208f10ed682a8c2c060c2f130587bec17f6082b059587f2c3cd6166b1ddc8d384a34d50e7bf0395d9c2d9e57a729b49241c166a339527f555d9ec2ce6767a9b485b3a8ecf1f250bff827fc124e16170f5b85bbc3d3e097f0a7f87f3c2bfe1d5f0e428293482ce6267183485b2c16a644f10aae94da4c2cf153528315059e180208f10f9285394b04a17fb04038281c10561e2b0595821ac2c560b6b1ddc9469ac4cf57a72a3390e9cb8cf147b36d382cac3a563bb8aa33c5ffc3ffe53692483854d4177e77a70a5f82234f5265993319587a2c3ca61fd33f995de9e8312320cabd3c7c9438ca09650fb28d38474964d0305b590e9c5aa66948a1d3c76b417ba0a3d0af65b69e180208f105dd87eec28f6082b0f1582cac10d6156b0e959469e16e217710618858c44fe15ea78b9282ee4120a16450e549129c2aba149933b88529463c65e27315354a9e3e267f78b153d729c3f6e093d041b5729e28be093d0fcf87dfc3e4e1def3d035129e287e166f18f1876b4ee4e0aed0b768589c3dfe5e270aaf8aba4149a4b86bb93c287c2c6e4726b393d15eca3f94727a593854d4127e2ae92a6352c9e3e4a1dad05519f89c2c061e030b938745c17fe0a530f429b4e43df6082b0fe5879ac69c261272f1385d7ac24f0a4d1ddc91d22fc4f1ce737135789e9c4e1ffeb713c2b1cec4d4e278e9a9071aec4f74c72dd1976acfd8e72270a2f854fc944f69470f925c89e3e4a08b90a2f854fc149a67873ee39009c3e6608b30f298554c28e61e733013826e4687a15b50fdc5809e3ef27eaaa013c7dc4fb8e1f330459852cccee21e530aa982d4c3fa61e330e65858cc2b164945060482844820d7dc7840085c646156149926d08720cd38e0b5304b996924a62969c78b9287acc176616f3200d85e92838f6b472f8d5fb1e2e4a14a5183499dc4399616cb0f658c2ac29321e5305a987d4c9b4215b30b39871cc136635733924826e2998f445b0f925d31ef28e54c78f9282e44be366d47045c9ad1cbb56178f2b8185b4c3da609d33b818794c2aa60b530b59876cc2966401b185593682d68f6d4528d482d4c289609d30a198534c11a67f32b6a3c7ffc28be531b0f8685234151a5c5abca3c7154a0c64946b4a3c294ca2d5494785c89f21c3f2e558725c39791afc8f46870f925791e39ce4507046f85c943e4a684729698cd2c469678b331e59e4ace2560b530e5c822e4121e1c7304b98213c2c8a5f1b185592f9466e64da0b423c7c943ffe4787042c854fc3d0a516b045c9faacb5521fdf044699e1efc0e17dea3c3c54fcf70f1f2528b5872e4121d4b878f92876b415461cbd055e8285c3dfe0a530f4290c1c2df955878f92876b415461fff354392aac2d1a6e870e5e8285c13be088f0e5c93882dd0f08df0e7387c948a0e090f2343c72e4ddca6b2b1d8d5aa1e39527b65285082d4c13a614333f995f21e3e4a1f0d29698cd2c469678b331e59e4ac16a6592b3b838795c2f2e0b572b838294cee96562b0e5c822e4aa5577078526854faae0f0b5704268215a8e0f1f250ed682a8c157a1e570f7f8294c3d0a6fe4a183c75ec2ef6082b0f1587f2c3cd63bb91a709c8828a0f1f250bb2853948c423e00a483c9fcc8f2571078f9282a8c3b626e06a083c5744b2f57e078f928294c88916e07955a855c42dc60ac52ccd5981e2e4a164511145e81e2aba143d049e9081c2a7e501b331087e5a840f093f0600823c4154677fb0e6882b443da20a170a5385c5c6502501b05dd85b9c1056086b0a9d853ec5f261f5516895dfee147e15ad0e518ca0417761fbb0a3d820ac3c560b2b043585dac15b6156b0e9593bec3ffa08030aab877fc3c4634e11ddc95bec2e9614cb0b578794c3ea616530e599b1229df75afb3d7d854faadf708f10f9287c1458557afba80d85f7ab5f71f970f928d38477722b490b3287c143ffe64fb0fef854fc3a5e1c8d2ce5593ee11be44fb859a830043c2a3c5335ea85352e1f717250f9287ffc17de) (ReplayFast.packedGroup 6 0x172d056285b8c16fa30830f9a547be11e21f25055187ffc2e5a1ce50a92824942dc61c890a3e924b43e695aef860d8586c10561e2b05dd8d6e2c5df1fff0e9a973baf9df164535d1573be2cde1ce705638728cbcde1cc730778298c3fce0af70bd085c942e7279b8b077dd5bccede1e670ad78267c12ee57af0bd093ebacedf1f712db7877c4e69d5b6fb1b787b5c2eae17a118d99e6e2c6df6d6f0bbb85e8414de570eb6b7c728c28c670cebab7c579c3a6e1d1f0abf9466429ee1e8b0ac58794c16a616530bc58302cd59d5e6f8f92874642d0a1f972b05820fc3c7e14e70e1f829bc398e6e8f2bd7971bc11be41cf23d7571be100215ad0b72820042b5a17ff0f7287eb414da091f0b2a85b7438960a4b0f2982d4c39966faf98349864a9f5f080128e7856b2af5f1ff315118e0c28f5f67752a05828dc100217250ad69a2bc3d2a16950f4082054ad5e1e530bc58732c16da30691c189ad2cc3266393055287a9416720b53040e85fb4f45e09730ee8871e2ad5f08010b92856b42ffe16d30ff987a2c38960b552cc985b74294a16a50ad287694a0c6081d0bf682544f45e16411cf65a2be10021f710b92856b42ffe1fff25178794c2da615330b3987fcc3d161c4b0f2a87554b3261fe5040a8764c172614a50b52856943b4a30690b6e87a0462e650630f2882544159616cb0b4e872742d121da90fe08554c16a61d730e3982be413721fb93d17c243c2d9e6a2f8e3e99fca945f17250f92876b41546178b0e658c1a470626b4b30c982ce42a720b531a9485274c79e1671124587f2c2c561d2b0415878ac16561d5b0b03855ac100e147b04878213c2bda1c7d1ff197a0c6ed563cf8f9282a8c121e084f1841871f4408e3a0105be8306c10561fcb0f3585fec7ba63fa6a8e7c5b943dca1e54a0e7c307c146e718eaf67c728c2ffe15b30b398592c6d16087904f1856f2b59f083f39675ab3eafd2518f2e495cb3ef7761f250e5187ffca19e14630a9382c9c2a2e09ef05bf82d7c151a15570f429353ce19f534f04fb5433e3ee21f250fff90d3c16a215f10ef887c1c38ce1de7045382d9c3d0a0a8d26a79cd3e134e534f934598d3e2f424178a1a7c7c94da9e5d4f8f4287e5ada9f754f39c75353eb4067c4ebaa7da53c39ce143f0563859bcb4061f96b4a7d493c287e0ac70b379c93ac29f1725059c854e4181e3a010ec75393e1836161b0f0d820ac3c56152b05dd85dec3bf671d8b927df13c3f2d524f847885c243e124c4ebe27d53ac7ee2604f0acc5313e294e3d552a75821ac2cd63f710acc820ac16560bbb05fd92e3ac09f0c01267592e3c3df60bfb041582cac3f961e6b0b358d3842ee2430f05b852e3e83ea1dacb9c7d8a3c1542768f2ec78ec849b1d5d8f8ba385e843d0d4d8fb2c787ebc2f421676b2c7d863cb31e17a1057b5663edd1e718f0bd085d5ae31f4f8304005463e8dca0800b0c7c75dc3fae095f13319ba3e3aa64b993d495da3e3e4a1fff0546822349946086f0bb387d1c3cbe7fc3052f58a3e3ffe788f05469328c10de17670f2f8257c3f5e174735db5e23e39460c1f30478298c104e413304af5823e398e0a6f0a2f9dc3c2eae31b320bc5dc3e2eee570f8b9285ce4a635470f84b79aedaf61f1c5539878aba463c54b0f95a49fbaae61f153f107a9843c63c5430f8f9089bc2fa1f0c01060d82b6cc292159904cc87b542daa147b0ae0852844051490f8acc82664a21f1c6924495843e3e4a0a530b1b8287c147e460ea707c30042daa1ed52f649ec928c1f093f04789603ce01e520f0a4495bdaa41f1f25317b871bcc81e16df3a07823842f2d740fb364829342f2d640f8ad3873dca2d61496ac07c7c943d0a16850a4b5c03e3e4a1dad05519d7dc15c61fc70bf38558c2ec61cf7052b82ae411c20a4d32f39af2496aa5c2905fe85ef4cbee082b05dd92a54cb9175f7ab7b859bca3ed65f7860d82b6c29f61efb0b6a8982cbd921642a8fbc7c9458325de7377b982a4cd916ef7b4508f2a411c214a6ab7bc23c43e4a08890a438261c149a0ab9047099b22a5ef36e30bfc58bde15720b76a17bc746489ee1f96ae7bc2b6c13b6082b0a9582eec3bf66102a27bd7a9cbe2e16370f92876b4154617ff0a9f9f9dc3dda16030f018238c29c617270e8b827fc185e0a5329bb82934127a52e6a9bbc5d7ca63617250fff87c34151a148d2c4b87c8c157e1fbf0b0287bec17f609310f57820ac16561db123545f9de63c61f250529918dce06e0aa3275b82774107a79b7223b8738c2c4e0a170be78557ca63617250fff87c34151a148d261b9625a88ef52fd05dd85eec3f76087b0415828ac3c56152b0455821ac2bd6159b040d82a6c10b6156b058d8266ce76d6bb78f869331c28bd73b7ab6b96a5c18021f0d2adb856042f023d5505c887382ab6f0b91281b873648ead79b7847882a8c169a1f4d0b3f8773c3cbe52fd05dd820ac2a767f56a75bc2e44ac6e6757245b854d4147e56d73f6b8517ca6360ac70b9287c943ffe41972c4b85234998e16050fb285194fc6e17df335c874ba916f17250fff93cdc2abe531b2c4b852342c0a4706a79bc30043e4a1fff2b6b9fb5cb52e553704c082e043e8e1d3505468523499761ec70ae387d9480ae24fcaa9bc7c943ffe145f0e9a82a34291a4cbb2c4b87d9428ca4e373f1bd6bb43d9e669704e7538deadce5e970bef558de3b9e51970f2f518de127a0a4d3e1b850fc55d2166f356b8739c158e6766be1bc207c166a4ad6b61bc22343fbd4c37845f858143b7e09310bc1872bc3b6215c3275487c8ae06f17af212b540de3e4a1fff24eb87c943ffe34e10bcc92f5ca6361d3520cb9155c291a08b936ee52f5e11e217250f9291f9c2f1e1ccf0b02822e4db4e152f33d187384144a16311d259ca942ae149d78bc387d1c1172531b0e9a967f2fdaf1f25043385d9cb62e0965350b55b5e11e20aa30fc285114a9ae1f4eb56bc589c970d4ad78600876b42bca1de505a38759c2f5e1f1f054f9fe5c299d54d7843794c6c832e1f0d04b7824c42f06))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174730ef875dbd88308010fb885c943ffe148d2e0f829bd450291016fc082b842dc21ee104f08291c2d8e1e8704438271c2b0e17a135cd829448a2e1ed30fc38554c2c8a1ca90ed982963bf0317250fffbb60412ee0af70f3b8261c2eae1f77043b851dc11ee14970e9a88bd4aaf66b9b055087bec8a2e506333f6820ac38ee15d30b4d859143ea615b90f799279c14ee15c5050285e93db0317250bd0be40565021f97060fbc6042d0e1e370a9b955ecd7361efb228b820ac39ae169b0fcd824142b7259fef8c0c5c943ffe42f70a878761c17ee1d0f0e9a955ecd7361efb041585a6c3f3645170adc85fdd550249e70482946a43fee178b04748794cd01a16d30f99baa06c8061e50d540c5c942b7217f70482907fb650309d705d78565c89ee0c0ed140c5c1c2d4e1567060bb12042b4ddc818aae82774107a84810b8385a9c14ce156705f38305c49ea17676240d207c174d8481f04082fbc10de2a290baf87d1c3cbe1c5f0feb8257c3f5e165f0ba39877bc1031f710b928728c3ffe148d2e0fb74042cc61dc70be3874dc2ede1d1f0a3f875fc13e20ba3059f853dc38ae1ebf052785e84a5fa1d3535cd82eec10f6082b0a95822ac2b361efb04cd984ecb0761f2f2d76912f3ba0391014a80ad4051a0217a16280634063ffe164752806d4063ffe09875280654063ffe0ae15280c74d5bc01c501fc80aa4030a0342f706077e4062b5a1fff0f36825b43a6a4b2ad480c7ffc3a6ade010b438751c85ee1d86c880c749c2b6e1eef0acf873fc2bee481f0547778063ee252fd05dd85eec10f6082b0515854ac1156086b0af58566c3df6085b04cdaf0042fe20a47041385b1c3d0e088704e38561c170e56ff2c1d984ec3f0e5aed1a668511b7803f4010ac28275c175e14ef0f3b9207c181df4018fb88728cadfe1f977800876142f0a1ed70ad787dbc3cde16770ab796ea4c276583b2d767c00780021f770b0f878dc3e7e44f70a87700062e4a3a0938499495c2b7275ff04bb82bdc2eae08770a3b823dc38ee506333f6947f42c8a15d3053b87d4c2b8a0a0519415d7fe873a45c52cff907fce1f608ceacffc54dc29ae1cd7046b947f4699a16d6a0ffd13dc17ee1d0f0bfb9ed74a3fa1ff6ab7fc2a842f421f7715a48525ab5ff1f25201f93efc154278ff0fb287594157215f70e7b879dc130e15a70fbb96b7c292d78ff8f9282a8cfefe08e3055f857dc2a7a1685379f5fdfe3e4a6b7f05a88719c3bce0ae704d3854f42d0a468304535adfe2cde143f2cbf854f4a5fa3cf5127a8261c3f761e2b0ab59603c292e1c4d1a708e822b2ff717f041f9eeecdcfd717f8f9282c9c2a2e1cbf04fb85a14c37d6e7f8f928307c94fe0ae10b8385b1c3d0e16852bd18221a94ff580f3e3f8569c3eee46830fcb5f1fe3f2e7fbf323f91a0c3d8e447f0e2f591fec07e16e6a23fd802caf46560b0f9f874fce31e1d5305a9901fe2d966faebfdfc591c14ce57a30f3753efe3e4a7dbf0ea38559c175e0b1f0acf8587c12ee153d0b4282ae4af461d96bedfc517c29ce1f2520df85ff4164e151704f782dfc397e09f70a9e85a14157261bfabd18555a837f1f250e6394afc2b0a1647053382dbc3dde1e6f0b3b854f42d0a0ab92bd18265aa57f1fff05c8874d4ac66580f0a1f922fc10ae1f770b7387b1c12de0abf1e7a9f02a917f17770a9e9bcfcfa7e17c705f385dbca07d6f3f8ed682a8c2c061e030a7185c9c3a2e1d570b91871343df620d5041587f2c49157d3f8e7382b1cca7e793f0a7795e8c2cad653f84eb9802c3e2d793fa61f938fce27e57a30bcb5c4fe3ffe172d0acb87134491642751f0587f2a9c7f6c3f2e1f8565c181e1c4d1245871f43f961d2b041582cac3af61efb0a3d89042b87f57a30fcb5b0fea87e1724a61fde0fc389a1f96aa1fc2ce4d07e50633c595e0fe2cde3cfd0fcb5a0fe2e4a0b3928319f5aaa07f57a30e2b580fe389a524ea01fc7464387e0a6f35ef8721c394e1fd70b9287ffc3a6a1739310f5af7ef776145f0b9285ce42f4275df04a38799c3a3e099f3f355d77e3ee279df0af8905e28bbf6f5d3c5e5e77e93be15273a9c5a77e8e2e1f24a4efc731ca3bd71df8e9c90bdaa3bf17a12b875877e3e4a1e390eb2872e42c1e42f7055082e5c389a46dfa1ea8ad24a5f95adf8e268c774741252fcb96fc5ad4127e4c9f0aae854f4a5fa17bb043d828ac2a5608bb049d829bc2b5a1ca30fff9767c2ada1d6d0ffe8200c18060a030fd18218c2a4e1e170a8b82dfc2f5a1c6d0f518768c16be09f70e5a82a342f421fff0e9a85c943ffe1739252f93b84469652d319a58574cc6561557203487d4c2f7e08990ec587e342c0a1ead0b57820b42b861db10a865297e10021f710b92852942d4a15a53b4c96164bf3e0c092f1987a042ca609530f298554c2da61ff30bf9879443aaa5a390eca57e7e10021f710fff853c4159a639f0f298594c151654390f40878b4aa721cacb1cfc5b4c12166c3904a85767e29ce759eb6cfc7ab4399a2f20bacfc731c387e419f0b9285ce42eed599f8bc58212c3ca60b530f45850cc85b1419f8fff92a7c12ee14f70bab875dc151a1fff0e9a9ba3caf5e718f354952a7e3ffe7e97041f8517cb93e0a37364f5727e2f427e6ab64fc5e84832d4c9f8f929c07c3c721f650eb2872e4157208b90a2f87dc43ffe0a8d05379dc7c2be209a70e9a98d3aee3f1fff2d8f8549c13ee1d35210f56c7e10021f710fff9647c110214810b7087b843fe208270b0087a1c3a6a17a10b2899e4cf6e9591f8fff9447c28fe1d353ab75447e2b5a1fff2b0f879b412da0af70e9a85e84fa55561f8fff874d4b43d461f8b9282414ea895a1fb74795ebcc43e7c1f1d7893ebac43f1757210fc5e84f3717c1fb8c794f4ab83f094d05e38779c166e0b6f058f829fc16fe170f0e7b9207e2f4242f6b80fd6b3c3e1a143f31778517affdf1791052c57fbe74025aef1d008306c1436161b0415828ac3c561e6b0eed85fec3ed6089b046d820ec2eb60a3b2af78d384a3dd55ef8f9282a8c3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d06048798c168a0b890ae899d9c3f2dbb118fb885c9439461fff0e6682b343cc60c09041287e5ca6d27b87230f85b3b86230c1f0f1fb3443fa231f25055c9353bba230a4d23a4970a48c429e10e688c7c95342216b53054a24444cc6b9110f42b644429de279537476e446ae569610ec88e9844672a3835239582cd4d3518911eb089603df8221f97670882ddc130e0b352e149aa5c8c4247494f08ded24541620e10b7e738463e4a0ab926a78aee4cd91d611e30887c932c2326630b2b9ba3b4c231c3f3747718462cce1e770b42ae84615721e475ff066847382226d35508caba524221797042b8565cf75629f8c908c7c943d0ac210d108db0dc3ffdc2118fcb90f542fbdfc118f928569c1572ec10ce08c2934ae0dec118ad38529c149a524ec608c23c43e4a0aa305c6a43842b0a1f85042285114388a0a470f238719c2cce09d705d785dbc29de09ef557082a85adc2b6e17df0879dc1572bfe1bf65876b49c9e6bc958708566413f61dfb13a1828ac2a561deb04ed9383c3e3a1ed4fdf0c7c9557c20c0f0e5c9fb2d11c1abe1bf6585c943e4aa9e10fb2822e43b1e26630acb8594c12a61d530ba99279c8e921e530aa982d4c3ea6162f0451873cc3ae616cb0539858142b8a08e90f218c1a48c3e1eb90e7c6a7862e4a6bc927ca825bc2b2e49e70b17856844cc616050e379a6acb8525cf7325582ff43e9e6e8f0f5e851447005b6e1adc487c93adc317250f1cb1b842e721e76e370c7c942d0a17250ed682ce4c29eece106076ab862e4a1f250ed687e5c3d0af8e10f1c854e42e720b390ec7879dc181e08e11d00bb3864e860c1b050d8228c10560a2b0f6182eec113615ed0fde821a43eb1f8e1ec70a1404f61dd8e18f92a638639727ecb35e48eee511c31c6f7870d70a47635b0e1be878f88ccb9190e18f92b6d843eca1d6535cdb3d83fec316870ea385f1c144e0b27227b8761b9ec30ac70600823c54ec21cd10568855c43f2da761a48387e5b8ec31d970f8b8555c2caeca60edb0c7c94ba9eab60f5b0de1a453f1ab61e9b08237b96c342f705d362d867aaa14a6f9b0ce114600269aae9b0c2cd4d4d193618600823c43e4a0aa30fff9cb7cb5fe1f0d5e60a4885b4c21cd1056887b442e121f090e8b856042f0216090bb385b9c291a09e70a5387a14d7369fa11eaa855c4172209653dcd873842a7a6f0333aa9ce243df609fb0afd820ac14561e2b0f9d874ec3c0e0a3b36119a9342dc62ad10f7e8775417aa0b74ed30c7c94ba9ef260f530c76b452660aa2e530c5c94e3be1c96f930c59bda4c1b26185e28798ba4c3093f71306498744c21f24f130c50fdd8c1a2618fa2824c42af18261860085dc416e21e310ad887103d8c3c861056385ddc3ffe153d26a78215c2aae3cc9213a854d428be148d04438715c2cae145704cb9368b90c31d197fd082b842c8e0a27059387d1c3ffe1d350bd0967f3ff439ba10aabb5e8428bd9fa18bfd8201c10561e2b0f7d87eeca5fa557aebd0c7ffc291a08870e2b8595c132e1fff0e9a85e84dbb99ba18b9287c942b5a1ca30fffa0a842ada1d6d0ffe8200c140608630a318549c16be1cbf0a4682e448dbea0a10bdf85e84d736757d0b9c874d42a9e91a10e4796aacae061ed30aa9879cd6342082f228b87e94bff9b1a18b9282414cc0d91a18b92aaa84766a2655378187bec13f615fb0415828ac3c56169b0fcd85fec3b36175b3a069c41cb5da082f0b578571411d21cf90ab9b28843ae5aaa1847887c941546083d297e82eec2f761fbb043daec8428f582a18a2f87ffc291aa0a105c885e85aa426b9b78509d5f5de422c230537856b439461fff5450879b412da1c630413874d4fa55a8a18fff874d4398e4cc6f850c7ffc2d8e1f3f0f37874d48e1da0a18f928719412ca3a4b297e9a40cb6061d3ef790c23c43e4a0aa342909d5f4107a52fd05dd85eec3f76087b0a3d8ad257643082b0515878ac2a560b2b0af587c6c2b361d5b0a9d87bec1176156b058d8201c1336093b0e959a77c3f32636d0562873142dc6611d0e44754863ffe156f04e3856fc3a6a4cc6c290c5c942b5a1ca3213a854d4398e0a6f2cfe879b412da08bd0a5e856fc2e726b9b3abe955ec766a164f0f7d827ec2bf626550415828ac3c56169b0fcd85fec3b36175b3a069c41c179e5aed0a5793e642f661fb36510c794c2aa616d30f998254dd5019221840087dc42e4a1f250fff85cb439020a8105a8877c417e21f070e338779c3fce1e17048b82d9c15ce148d0f738229c3d0a40fd35cd8269d53820b913abe85e842e7217a778e0a2f047992557b33aa9f9e498ea3b350f7d827ec2bf626550415828ac3c56169b0fcd85fec3ed61d9b0f0385d6c1476740d38838519c83fa0a45301662f06107a52fd05dd87eec10f6147b15a4820ac3c56152b0595857ac3e36159b0ead854ec3df6156b058d8201c1336093b0e959177cd3be1f992d768519cc6da0a4520fe6a7063e4a1c6504b29b7f3e38386c1297e82eec3f76087b0a3d8ad2410561e2b0a9582cac2b361d5b0a9d87bec2ad6080704cd824ec3a5645df34ef96bb456c586c18f92955ecfcf23b350f7d827ec2bf626550415828ac3c56169b0ecd85d6ce81a2b633c5e876c49af9bcc1840087dc42e4a1f250fff878e43eca14650f328759439720ab9045c85ae5ce821c81054082d442ea208d10f838719c3bce1fe70f0b8245c16ce0ae704d38769c291a17a10f738229cd73645170fd385914120a1ca90fdc98f14850a1672f3a0c5c942b5a1ca30fffbe5042ada1d6d0bfe87ff4140608630a318549c164e151704f782dfc16be1cbf04fb8723c2a9e148d0bd0874d42f7e15573b2c9ae6cae0645170f69820bc2aa609050f399981bf28317250fffb72051482094d0ee385f1c17ce1d370bb78747c28fe1d7f0b2f82cfc29ee0b0f0527852342f421d350f5f8715caaf66b9b0f7d9145c105615cf0b4d824142b726d4524f382d4c3e5e09d304749a034ae058a41f62082fbc10de175f0bb387d1c3cbe1c5f0feb8257c3f5e) (ReplayFast.packedGroup 6 0x1ef50aa185c0c5bd9cd718f9285ea4da261f45054c87e642fb23a4ad2b8c5c9572e21ffec2b8d624ca905f9718f86b65c372e317934e68765c63ffee6d16f28877fda662b0d0c4b8c7c942b260a650ab28539414a63e011f5585fec100e0a070415878ac16560c1b0b1587eec16d6248b2a92954a532a2a95135c9826642b321f690a54908a4648632c3793887c34a945f2718b9287ffd10e2160f0e67854bc3ebe178f0b22828142b8a17a53d999dc0cc3521cf30579827cc3ca615530a6985f4c3fa615730e6582f4c3b66148b05c59ee8cb9b25782c438c5c9495e6bfb17458828bc135e168f0ea79c63c140a7ceedfd8c20042e4a15ad6ad8a2ec43a520b2904368735c2dae14d7046b857142c8a17a52f6782bcc3ca615530bd9876ccffde1ed8c5d8dc63c2ca609530ea98234cdd1e1e530aa982d4c29a61cf3044587a2c2e96168b0a1985b2c28967ca552d8756c62e4a15050f0282d3b4b63f1510a918748d21a21ff6dcd8c7ffc3fe61e8b0ba582d54135a1db50e917c6c72362248b4d9897fbb23631f25055187f2c2c56082b0f15875ec100e1efd05be875f42dc6204705628a91b6d63174b17b198f2b2d63178d65688eee4ff62450728347eac63e4a17650b3295b851562aab1f5b0941a477718ab199409fec41776147b041582cac10d6176b056d874ac89f5bcb18e9e823844d264fc370988c84d6da18cb1ef28877bbe9631f25224b8ca04e0f6bb30f258c710428d27ec8e258c56b439461ffd040185eb438da39b8f458c5ffc3c5216b76f2885edbe16317250e518520c124608790aa1a8b43816317250e5187d0c12461cf90581ac983de631ca30e918548c1606416afb98f5cc43a7abfd0eb98c7c95f462c2310a728719412ca3a4b2a926ecc638ca09651d2566cc63b1aa33127416acc6ddca9951060d8b88cb5ddb331ef28877fba6630a8d2a5185afd46634fc32a9270cc7bca21f7ec198c30043f960a7b0e208206412b9ed31856d8576c10560b2b0fe582eec123696d0ca98ca8ac3945e5318a8c87a634a631ca30a19870cc16a614d35c68907954ea209cb1115724c628f63280c498c76355ca1f1318ec6a58c463fa552514ba784c63e4ade310a729fe24b0923e231edc778c675ea3595056d8276c1056152b0fe5829ad04c1d631858aaab432c631f250f82abb434c631f250a42824c42ee1fa318498aa8c4aa4ac2310ec6bdf43546308f10f9282a8c17761fbb7de8820ac3c5608431215708c6180208f10f9287ffc2e5a2bcb67688a5d418360a1b0b0d8786c10560a2b0f15854ac3f961e6b0b4d85fec3b36175b0b5d97eec69c256fb0b26824c43ce216b104d887224388208c50a34989eb7fa3144d258777f46180209990acca1f442fd2146914007df46db4e87d1060d8786c1056152b0535b05430fa3490f0ed67ef46180208f105dd87eec28f6082b0f1582cac10d6159b0ab5874ac3ce216b104d887224388214691b157774682f615accee8c5134696a4fc333449c1acff11f5d1d0e89c6a43ee217250e5187ffc2f16084b0f2982d4c3d16174b0b6582ab4145a0c2d06048798c168a0b0341688248b43a314330e1982d4c29a6084b20f2ae3441396667ad768c76c416e1ced18ed68fdc4a21e1598db68ca24c3c6277eacb68d51ecf725e6d18fff87a3428bdc6d18b92b6b4438ee15050efb76b462e4a1d050482828bb55a31e310fba72b47fca2b2d119409141b65a32aa37f288ca0458a9e2d18f469477b45a309450f3170b462c6edcd0c168c7ffc399aecd0de68f794417fddcd198f1a7347bca2153ef668c20042b5a1fff0af98242c3d1615cb055687f8c15ea28b905da6134610f25af30e916e34610969f50ec68ed5443f6d98d1844185c0d51a315ad0e5182d0c2a867070d868c5ffdfea21d5ec868c56b57ea21ca2d068c5c942e72266325557fd47bca21f5edfa8c5d0c3a866a7acfa8c232ce3521522d7a8c732c2d961e5305a985d2c1096a75138d492c934ea315ad0425991ac83c9fb518b9285ce42ca216d304e98574c3ca60b530fa985e2c399608cb20f28762ce3528351bc3d8548bfaa30c0128349e1a59b223ca90f6a85b54133215152b646d54618468550eaa8c2a8c2ef608070efe97f2417f985518b9287ffc2c6e0bc96f28665463e4a14b944a86a5463e4a1f3935fa6254649720998f8a8c5c943ffe09ad378b85e942a8a2544e0a8c7f2c3cd656faff28c2eec432a2790ef28c7c9414a60a1f67286b946722608f0e728c28fd26c21c55049e850fc127e8c110a73a19438ca36d9f04d661946398e083f0537828ddd4a19a518b5889d43d4a31f254ec8b0944144e0c170a778595c3d0add915c2887b7b84a31f254c289603de8a28c510acb879dc149a08e15d086314728a2e450fa28c529c2b4e08e17e0865146577256f6f228fe1442f2e0a4d7e8882ddbf0a30b353afb6e146149a6a976dc8661462e4a1f250e8c85ce5ff221e470b3382ebc13de1597428087a14149a98e0ffc8c7c9587221f650eb2872e58ec20a4d7fb0a5e44166a15df7dc865e478f2215176dc88577b8f239b916dc8bee46183ebd910f0776e475722eb90cdc8c559d96c1eb919ddcb744357231fcb0e958d4c410560b2b294b875ec3df6147b117c70e46158e1ce71574b92437b230859217b77646166a1edecec8c2a85862215357ac87364618363e233e897d6472b221ce75108ba6432b23166f0e288214428a21ce774c8a6645532215c6ccc8f52443fbde991ce08aa84353231f710b9287c9439461fff0ea38289c164e14870f4282934adee66c9133187d943972165304a98754c3b0e1e530aa982d4c14661cf30f45824cc286616cb1834b0a44960a1ccd056687cc43cc60c0905b882094adce461f042370a463ee21fff0556828b4185a0c091a6282e2413a215d10bb895b9c108dd491860fa9245c9234a270fcb692463e4a1f650eb282ae411bedd110b2b8555c292e26630b298794c14661cf30f4585ddc3ee217250e5187ffc4cc61d5305a9850cc2d9630695d8882ab4145a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17250ad6879dc181e1d8f0e82a3ca42ca61d5304698794c16a614d30ee9828cc2e9616cb0a259c6a490365ae50e918548c2b427ae4c794c998c903654653db29c6a416ba4a6105a982b4c13a6143305d9821ccd835eb298563828fde651cb298b92874157191f3298b92a0ca43a0a1ce70f928b06534521776c194f24a4294e1f255c648569c15720a857094855743a7a55250bb382eed7a12d7f138c7820ac2dce639304358279c3b1a8b60d494d463c9209c9298f92ac4a4157289c8d894e68a51391d129ef24858ddc2530a1f0563ab8a416a216a70ab382f9d7192a2490ad36b8a7cc521c6704eb82ebc2edeb8c94124879dbcc53ea2904a68779c166e0b1f4d14ae32439ed9a298e8cb8123d453f5c97214820fd24520bef275087465fc919229ca14bf0a42eae1fd718d998d3bf853f1c955e4ae3243e4a1d770e3baf425a492a0490a429488410ed94298e8ca0523c8531c557c1487464107e8148fc14c307c107e08010fb88728c3ffe8bc90e4085d443ea21e0105808269c3ece0b3511498229df192cdc90f7382b9d5ea2f7c951648232bef93ef3138d48237416ba178b0fc58794c2aa615f3048585fcc2e160a1559e46af26292e1f175c6462f262eee0a375c646cf27279215957ee464f2639461fff0491851d42a863720fee4c728c3ffe0b0305118798c185a0bf4e6e4c2cd44526452afae4e0324107e0c1f0400856b411bee1c978e4a27241202086d0bab87f5c636617a1279c6272771921776f8e4c5c94134e0b670b9c98d3bc3930b351149b7b243e2e08a75c648525bbd9308010ad6914adf192eac9049482ca4394e15370f1b901fcb3260b530f45825cc11961e530e65bc2c3d5931ca30fffa0b24134e1ee70573abd44290641e55164c2d4c2b16c650c164ee3242b5a1f77047b8520c80fefb712cc982d4c3d161c7304b98212c11961e5304918732d0311f8c98bc6bcd83719317250b9cadac541a216530ea98234c3ca60b530a6987a2c2d96144b38d4a1dc301931d197f24a05242bce1d3728cc87a2c2b160b8b0f2982d4c29a616530bc58302c119609f3056f87c942b5a1c570542b15247c02bd490b2f9c63cf94a1d5505aa8548c3a461d9d050e9ee837a930b3548c49462ce92e96b166c4851359b220b0f0f5f82cfc2b3214a97c44715262e4a17fb0403b162410561e2b05278306c2c561fbb0a9c85664133234b9211482c3cead61f2ec0a4c539d2f11fe498f338747dc091de49840087dc43e0208810a4082b842dc21ee10ff885c1c150e15477da887a1df4930a6f0e63a0923b4931cc718f187c9415720a3f0537820fc158ea248e924c7ffdafe2599f3e5268926127e1ce74124c59bdc091fc498b92830142a0a1e050fa7b7f442c5dcc498ed682e542bda09d50bde9d28328930c010b92854143c0a1f4f0b178af2d2da20c1b050d820ac14561f9b0ecdb92c42fd209b10afc78126287e9788d024c5c9416728049b8c7995abff130c010af587f6c286a1c350e3e85ef415821768fbc4c2cd453f21e153e5565e26183ee789fac487c34387eab894dc4a734418464912cdc4c7c94150ad970d5c4c74f43ffe9cd10611872342d1ae6d17ec48f2a411c291890bcb7f6267d261f250542b362429bec9890e6f73626166a45077ea87d6262e4a1fff5184bbc2572e2a9894e68716262ff608070415878ac1836162b0fddaa54353130a3778c4726263e4a0a855e587c626387ee1890fcb74626795291899a059779bc3131f250542bba2411bd81898fa182d0c13720b6d040ebc2c3dd13e509059a874f411c274974b5888a4c8a5617256544854143c0a1d2f0b678af2dbfa246a517118306b95131fdf0bef9864cb3260b530f45871cc16e608cb0f298732d51123e013fc4b3644a316159904cc8243c29521f697c4485b3c3d72dfd16058874bbf11317250a418591412461f43298a6a2262ff608070415878ac1836162b0fdd856652da209990b67908a429061d2f0fa18248bde131f710b9287c943ffeb33105af85e4d89621d3d05a9850cc2b161ead04d68577c166a22930aab82a1411c274972295a5ac4397e3eeb0bdf68c2638aa1c3f0fcbb942411bdbd098b298754c11a61e5305a98534c3d16174b0b658512cf94a8770f284c5c943e4a0a8544b8a15c54ae2fef1055287a9539a20c237368878fd1812c1090a2f828dcf94aae08e084c212c16a661930b92854e41672aa090fef6b8262e4a860905dca582416726a2f0b07658276fe217251e5382ce4121d86098b92b08256fe21539059ca28255413084f66048243b141317250a9ca87c42a46e5f13889857a5ebe1c2098b928733c2a720b397db885e3c2c1e0a5f6604c71f5e3618c098aae95494387a0bbb0bdd87eec10f6147b0415828ac3c56152b0595821ac18361f1b0acd8581c10b6156b058d8266c3a5634e112458517c2e4a1539059cb2fc56fe208d743f8871f59ae1b7f18befb5fc670627a9338c7ae6c46a565c92c3f8c20042b5a092905948735c3c6e1483426872fc6100215ad0b5aa24c543e21d230a918540c3c86b9f10adcb37c41202086d046baadc439adcdf1f2f8b57c5ebe31c4f7db887a3babe31f250af489cabcbe385f17db8920942e5d85f184e787d0c169db9f18f9291695f46209310edc875e42af292610a3487e946586ea612c89687c611960b5330c987f7bfde317250ad68728df2e282f10eb687ff410060c03599882d7c1846400b055087684e31e16530f298774c1216174b1bf58588c2a0a1e050aae82954105e16af2330b73c4397d82f1851ba73441846ecf0ee78caf2d8ee2f730f678c5c9428be400b05509c63c2ca61d5304699ba3c3ca60b530a6987a2c2e9616cb30c98512cf94a87710a82878156ee2552505dd87eec10561e2b0435855ac69c2cf710befbe8c51262172ee7b8c273c3d9ef13105a76ddc62d9e1d2f0bef87f7c5796c7718ec69fbab0ee383510e917edc6c3260b5304658548d31a21d22d5b8c728c3ffe1e374d98854dcc3265e9305a982fcc119616150a918748c2caa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb9045cbdaa3bbb3452b0a268cde3dbb317250602874142a0a1e050eab857dc185e1eaf42eca86a42ebd85d98f92823843a7a81d9756cb7b643f960c2b05328559410560a2b0acd8216c2af29a5105fc607662fd209b1297b8fdc3bdb31f25756c87f2c1856162b0415828ac3c56086b0acd8756c10b6156b1a709ea943f4a162513a89a193d5b30c01135487104143616310a34828ac3b361d78f16cc28dc183ec2d9850f85c95e1b20c050e82854143c0a17770a1fb6924158eb4d9bdddb3d643a7af8d9377bbf6a4294ea8d8fc6cf3d643a7a08e17ed48739d51b316cf1354874bb11b36e8f40247c36730d216b55bac82a84287ebf592b8796e8db4921776dfacc517d9eb20ac70e738eee43f2dcf598e95a46241656c930dbace5d64f776eb28cbacc7155d6b2155d0e9e85ddcccd617250b9c8998ca035eb59e89482b1d1932143f1149a46258cb21f970bbb999ad4a62c1a946acb356413ce178d45b089ed47089cd59fc6487f7b1ab3af510b9287ffc2e722663280d9e72c16ba08dd7ae885e2c3f16c1590f96873343ca61553546885d2c2fe6170b0491856556d51c1598fb885c943ffe173913319406cf396f5d10fc587cb4159a155306048eb8c1266494528f3719663e4a1765043285995d4b214850fcb7a96639ce1dad0bbb999ad4a62c1990fefbe325e6c2b7990e6a85e543fea0b950bfa94025e0b21d7b05bd85dec10560a2b0f158776c1776083b04dd871ec14b609d50af6826142f7a34eb35908d3641139f0598efe82ff4e9c26e4505dd85eec10f6082b0515854ac38b6081b042d8266c130a2add0adc820136f330c010551824542a2a17550e20b66643bfabd9905dd85eec10f650930415828ac2a56149305498716c1176093b04c2872d42f62170cdeccc76b42bda29e9042e871742ff61ffb0403820ac14561e2b0e2d8216c3d3609850adc85ec41009d9998ed6875ec2ef6082b0f1582eec14b615ed04c2828642f621fc31a75706663ee217250ed68728c15461fff57a8a7264299a1f2d05668733418121e630a89820942a86b8d105a985f2c1126167d0efe875ec16f6082b05158776c2ff6083b0e7d827542dc6087d2cb5850d4163a0a42ce4cc5c95eba21739133196dc319331d190e73823c415469f19046688a4dfb529189744c87eec3c560bdb04ea7a2663e4adf19584c85d94e24291e8d84cc76b41332159904ea928a49e4215ed0aea8797439a9df19c38c87c933e330b91678c850fd2311cf19847887c941546ffe905a688a4dfb52a4197d8ca1c66110a40a8fd8cc30043e4a1dad055187ffc2e5aa1190e3eaacc4b64a4f210bb285994150a4a9b48f48ec6de1c2082b05bd85dec2a3617fb0515878ac113609bb0e3d82aec3c9ae119048a87f542a2a17550af68236429b21c410fcc875f45236833105e68dc4bc23382190e6a684663e4a1dad4b0c85d947c0209990acc85fec9452082b0af6857ac3cbad2e90e6a658663e4a91e904158776c2ff629e905bd85decb8520a2b0f15877ac107609bb0e3d82aeda5d21cd5410c82a148a5182198600876b415461fff0b9698c843c9a1c41662482e5410fa0c130af6829a41139a4198f9282a8c3ffe172d05dd87eec10561e2b0ead87aec3af608071f009424c3bfa09630b4985f34c3962dc2fff4c7c9511d20b650bb2821942cca0a85044285c15d4d299e905dd85eec3f76082b0515878ac1756176b0af582b6c39761d7b05758206c2ad608071d8d82ff43bfa17bd0a1f8300411e20aa32849926ac2afa0a937cf485454106a1c410bb485cc4ef561e990f249e193f3d3ff890e6a98c85ca6199e98a1f88a4c953691e9041585fed7dd2362314f4647a62bd61d7b1d8d9d385a5d2f86928046fba63ffe172d0f958776c2c761f3b0bfd872d453d20b7b0bbd970a414561e2b0ef5826ec39f61e07055d87935b9d2d2e90a1a8735410facc48e974c30043b5a09150a8a857b438821769040c87a63b9d30c010478876b415461c7d2fa5850d42d821f11048a85d5438821c890af68290c176208190489872842dc61dc32989623a701d2518b4874850fd566190e98fdd878ac100e143f1f00603a744d2916905dd85eec3f76087b0415828ac3c56152b0555821ac2bd60c1b056d872ec3af608bb0ab58201c127609990acc928a49c1eb8690600823c42a2a17550e2085da4aad61f2166b482ff42c6a3e010484822439ad308f10551a95a42e9a6e452fdd82a4c3bf9a569855187ffc2e5a143f372297eedaaa21cb50efe85c342d261e4d1d25859e4dd099169e734820ac2bd60c1b056d826642b3296d1251485da42a2aff88e734c30043b5ac669048a854542bda1c417534955ab8cd31dad0a1a870d42f7a15ed5534ba9a6287efda8d534c30043b5a09990accb86a43cba165d0560a0cc344d31dad0fed820ec2876082b0515878ac17760a1b0b6d82dec17d609990acca5b44945217690af685455f0d3e8690e6a6e1a639aa5ec97fc4661a6287e9068f434c7c943b5a1e5d0a2e8fdc42eca1dfce834d477c39ed90698fffa3ea4158ebfa90bbb96eedb491bfa98bbb874f59f521ce751d485f7b9f531ce768c463ea63a32aba90563a5ea3af53baa9549465ea6a3be145f1940851ec16561f970e9585f7c39ce3bb946d46aea64526f3a928ef8517be75391890563b4ea62fbe1f970e739c62b4753dda90e9eae6a43f2dfda9860d8b88d9b21dda98bbba734418468da966e487e5b1b53155d0b9285ce5755226630fcb85134e92ec9a93bfd85b3b73531f250542a774333535bb93b3c8a3450ee1c9a98f92852154c625c677a588d2d4edc9e1a99178876b343535ba36d24706a63d16158b0f2982d4c2f161ccb0465a9d44e3529530c754eeaa51e51f6a9eb5485ddb6d531eb504fa75aa62e4a1d055d54a1aa34d53150f47948513b0d53090f47948213b75531f710b92856b439461fff0b298254c3aa608d333358794c2aa60b530a69873cc3d16154b0ba585a2c2d96144b38d496b943a46152305b6999ece4f60943387c85a0b0953) (ReplayFast.packedGroup 6 0x1d87674285e1b648b08f10f928287d308ac445055cb71141112a0450fa377117e7720a1f7a228599c12decaf904377d117e7720a1f7dc28215c294eff0505cb71117e7720a1f0ebb8261c3ceec044cc22ec114130e1e770ad382dddf70aff84d822c7ffc143e1d356d2478117090a1796d022eeee4298dc0458ad3a02143eedff85c242afe163e4a93b90f1c82ae4397208b91c958755c3cae14a70fffa4ee5960a1e8d5ac28525bf70b16375dc2c739c127e0a3f046f85c943e4a1fff79dca4ee42f260a1f4cc287155810a0b3572c287ddc3a0a17395ac2aeee575521cb9045ca9aa36b0b1fff49dc8287d6909e5858f92bcee4143e0ab90e9eb3d644526d3a8ccc2c7c950d0a1e39055c85ae4397208b90bbb85c943ffef3b949dc8287c3a0ad6850e2f8583c2f1efc856742c5c943ffe93b90bc9a3aa3ad0b17250fffa4ee42f261e8d6bd461a162e4a93b94a4287415c10a17250fffbcee527721793050f8717db90a15350b9aae3242e72fc858f86872355ff1dc858b9287ffd27720c230bc98287dc5b2b4858f868723500099485850fa12143aee7bbb4d14612162e4a1fff49dc8308c2f260a1f0f46b8b642a6af5890bbb6c216143e08976f8282e5bc10b1fff7168a4ee3810b0a6f4042f4c143f2dff058e2b8555dbe0b0a370e638539c3e4a93b94d7c878e4157216b90e5c822e472563c49060f87ffd2772cb050f8687235dff21496e582c5c943ffe93b90bc9bdaa3a60b1f250a26a20143c721f650472851943aca0ab90b5c872e411728ef90e1f828dc3ee217250e5187ffd277217937702855343a9a1dc70af38747c2afe0b0f0a7b82f243a0a0adf059a87855bbb20aa13db282d4c2b160aad0e46a17e3dc0b1e3f4702b776411bd8e0585508298416c23bb90fe5830ac2c561d2b0415828ac3c560b2b0555821ac15b61fdb042d8736c3b760b0705ed851ec78922ae90bbb85c9527721d05046f876b43c2a08d51059823c43b5a1fff0b968515428ba1e5d052e94a5c13261d2d0a64855c43ff209313f55620162b5ae00504b68209c3fcedaf8f002c539c398e0a374d7c600162e4a0b910b9cbbfe5e77217def7fcc7e5d5ff3145f0f92a1fe42a6a08df0f0aa57e51df21d6505b2b59e30ff31f2549dcb77e4118e9af90fb2823943aca1cb9045ca3be43c1e1f8f677c82a84f6ca765905a98274cae05ddf98f9282cd43c2a95f9477c8759416cafab104e3babe32bf345073f239aa5d556285f98f92876b43acacef91ddc82d843f96162b0e95820ac3c560b2b055582b6c3fb60bdb0a3d8235413aa27330bde857b4172a1fdee77ccad247b498ef999409fec45691b6f98b9287ffde77293b90bc985ce42f427c792d3aa66a3b5f31c3f4d7cc307dd5f3083f0f1fb2be611be0b3564bca4be43e1a8578c97cc5c943ffef3b949dc8308c2f261f97427c9d25de072c9a966e4874f46502c6d115a482f2530d2fab10e46823db09f30c01047885c943e4a0aa30fffbcee5277217930fc282114288a1e770e9e82a1411c2452b7098b92e5da620adb0b6d8276c2bb61d6f0fa7820ac1456152b0595872343f96163b05dd874ec14d6091b2f10aa544156a3f710acc8303c3b1e42290b22824e42c5e5fa50fa185714994a09236ee88540c2e06d6312f3d871043ca61f210e7982dc4139217a4c2bcc59bc2e4a1fff49dc8308c2f263c49616c725e62e4a93b90e828f1242cde17250fffbcee527720c230bc9a61a43e1a1c8d0fcb9d25de072cdc919408ad25acf3fab10fef659e611e21725055187ffde772094d05a687d34119a0ae305e387f1c3bce17e7059b87cdc16de0b1f0f8f829fc2cfe0b7f0bbf8558c2e7e0bc90f9287ffd27720a57743c82ae439ee16df423cb8b443cbd8479c9dc8308c289a1e15059aa41e3d0f3cfb90a269e5ed27720c230b6f8785520f3bfb9041587f2c17763bb91940bde237f7393b9061187f6c2a7614fb2a5573ee62e4a1fff49dc8308c2f261e5f0f46b41a534521535716c85b7b777317250fffbcee527720c230bc982cd530d1f3b98fffbf6e42d1a93b998f1b63442e4a1fff05e4a7343fb7317250fffab6e42f260ba561686b6e614de083f0b92b10e4180a1ea504d28c78c2e4a1f250ed682a8dfd721eed04f68580c3c06090304718538c2e4e09170e8baf3443a0a15f7055cbb763fd7317250f9282a8d95720ae305e387f1c3bce17e70f9b87c7c14fe167f05bfb0cc418461d050b6f873dc157282490a9ab8b63957317250f92ad5442c6ed4b90b9e8209c144e1fe7060b853bc393e16ff0e82854143c0a1edf057b82ae529728248ea5cc539d097194b98a9aad363c9731d3d4a248dd2df89184b9847885c943e4a0aa3639c87e14108a144505238791c2cce09d705d785ebc39de09ef4658874142a0a1e05721c8565c3cee1f4f0b17821bc157208e10e9eb7f446e969448e39cc54fc2e4a1f250ad6874142a0a1e055e9c855b42a4e0b270a8b8767c15fe09f7055cb9e242a6ab4d90aef6f4e63e4ae539057085c1c2a8ecd39861387a1c1572fa490a9aad364118de5398f92876b55c720aed0b138285c296e149f0f2b85bdc395e17cf721c82ae42abe08e10e9e8aba45b961d7b0bbd820ac3c561fcb0b0d89aa35c731f255e1c854d50c720ab904bb85d5dc8720b77059a875db0c738a39551c82b943a8e15677f24825db54739239721c973ab147316870b5382f5dc0921756c91cc50dc298e081f0bcb82ddc11cee188de1cc7c951872b4390bab82ae5c5b21436c61cc7c9560720976da1cc7c9507b2e2d9046f790e63ffe1d35446c710e62e4a1fff05e48539c127e1e3f051bb0b4418461c3f681c7c0e79eb23bb8d81cc2ae50071d0398e63b00e320731f250f4382ae5f491c039860fbff630073e2d90ff77ff6663c6a3d90b1bb5f64147e08df5bec854d596521776dbecc59bd85b1d7d98e8c828fc11e20a1f6deca6f641112f0d90a6376f662a6ada48cdececf6411e217090473b8b642a6aa248d9ece09242a6a166f786c8237b47b31f250f1ca0f661572))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fff79dca4ee5978a1e8d7dc2ac21410adefc58bff87ffde77293b9050fb2f143d1a1e290b4385a9c13ae0b370a5b85adc2b6e1e370f8bb4c143fadcbc5851b8307c14de93c4d9e2c287d810a1faec9e2c5ffc2c7e96790e1f8728de772a6c50bfe8218c2a4e0b270f0b8545c3b6e09ef057f872fdca8a0b5f0b9287c943ffef3b949dc85e4d1d8a37eb0ba58794c3fa629d150e282ae4713e09f6d0e2c5c943ffef3b949dc85e4c713e1fff050f827dc3a6a8248c762c5c9527720a1f04d287415435209f6d362c20fc2e4af3b949dca4315f98a15970eab8215c294e1e5704438229c112eb0851e24aed157f0a1d0570227f3162e4a1f250fffbcee527720a1f44628291c38ce16670eeb873bc2bde096f7da2826943a0a1e77055ca09243a6a0a1f4d7c821bb118b80c50e938245c7892fb84c862c23c4111217270a43a03162e4a93b97da283014134a1d050f0285414158e08010f928287c2c6e87450f8085c1d9a7187458a73bee13f68b3c495da2c20043ee217ff79dc8539d4a8a0ae10b8382a1c148e0bc706138789c3a4e1601057885b1dca8a17470fff8287dea8a1d35481c7d51727721cdd0fff874d56df1e545850fa02134a8b093f0b1b8c78c1546967964a28738c2c4efb850f2b72517648a1d19704285c943e4a1fff79dca4ee42f260a1f5322ad9142cce096f0437b2be42e721cb9045ca12a36c8bf3b97dc28215c294eb084d322c23c43e4a0a1f044487d1c298ebbb90f1c872e41172) (ReplayFast.packedGroup 3 0xfa24f992c309c102e149f057fa0893c64b1fff79dca4ee4143ecbc50f46a4095524ad5257d128559c2c3e1d97698282fbbaa4b1fff79dca4ee4143ecbc50f46a40942a2e1cbf0aabb4c1416bda9258fffbcee527720a1f65e287a35204a0b5105738229da60a0b66ff12c7ffde77293b9050fb2f143d1a90250b9e8289c182e1cb70a77873fc3e7ec08504af61896158efa258b3787ffde77293b9050fb2f143d1a9025411285c1c150e0c270e9385b1d810a1746c112e4095984a1ea70b9b82adc176e3c49501273097204a1ce77212875fc3aae3c495dc279097884a3c497812710963ffef3b949dc8287d978a1e8d4812871fc167ec0850b2f7c097204abb850f2ba8093204b17ff4b3c825fb404b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3c50f3767c97df8a31e37f12b9c952e4a1f070ea382c9d0c499725d592a1c93ce4b1c6705d7827bd0c498725f992b8c94150e0aa70beb876dd0449ab258bfe8245c2b3e) (ReplayFast.packedGroup 0 0xbff87ffde77293b965e287a35204a9f250ac28591c14ce15d7047782bbc3dde))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 38 ||| pos 39 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 38 ||| pos 39 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 38 ||| pos 39 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b38 : f 38 = false) (b39 : f 39 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 76, 78, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 38 ||| pos 39 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h76, h78, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b38 b39 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
