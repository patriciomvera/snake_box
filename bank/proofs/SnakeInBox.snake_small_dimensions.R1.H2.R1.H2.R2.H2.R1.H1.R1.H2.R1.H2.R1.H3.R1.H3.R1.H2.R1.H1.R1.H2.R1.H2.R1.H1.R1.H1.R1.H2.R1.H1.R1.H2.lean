import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed33Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(11,false,true),(11,true,false),(7,true,true),(22,false,false),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(11,false,false),(11,true,false),(7,true,true),(22,false,false),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 87420906365063)))) (.fork (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)) (.fork (leaf 1187857) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1237015) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241161)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 103915996995749) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 103915996881045)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 93694038668630720082395158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 66524816023607) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729259986953)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 59928551661581))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301381) (.fork (leaf 114912724033677) (leaf 121510062301325)))) (.fork (.fork (leaf 130306155323533) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345474265))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 15504007363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 149311194236051052899713198))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (.fork (leaf 62129856913489) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300565) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4292943) (leaf 4309327)) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4325759))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4473321) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067235512366))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (leaf 99516339626117)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 128107668906121)) (.fork (leaf 66528305913909) (.fork (leaf 4243717) (leaf 4243741)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4325683) (leaf 4309347))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xfde07de81ef43778177a03bd876f036f40b7a09bc01bdc3d781d7a06bd055e015ec3978197a04bd045e005ef0f9e079e81cf43678167b019e0e9e834f40a78127b804f078f41c7a063c0a3d808f070f4187a043c083df001e0fee83f740fb837ba0bdd80f7077741bba05dc09ddc03b83dba0edd036e056ec05b839ba0cdd026e046ef006e0fae83d740eb836bb05ae01ae875741ab80abb8257005743cba0e5c065d82970097438ba0c5c045df8217001743f3a0f9c079d0dcec1738073a1d9d06ce02cee099c019d0f4e83a701a760a9c029d0e4e8327012778227002743e3a0f1c071d86c702c74063a1d1c0d1dc0a38123a011d0f0e070ec0c38143a021d0e0e060ef810702074003a1fec0fed81fb06fb417da03ec1dedc1bd80bda09ed00f60f76c1dd80dda0aed01760e76f06760276823b401d83edb07b603b686db416d806db875b035b40ada096c016d879b039b40cda0a6c026dfc38d818da046d0436003687eb60fac07ad0dd682eb00eb70ed606d6816b41358035b0f56075681ab41558055bc3958195a04ad04560056c3e581e5a072d0d960596e032c1d2d0696814b024b6012c1e2d0716818b028b7c0458385a0c2d02160416800b61fcc0fcd03e686f302f3701e60ee6837340b98139b00e60f6683b340d98159bc0598399a0ccd02660466c01983e9a0f4d03a60da6e0b4c034d0ea6835301536094c014d0f26839301937e0a4c024d0e26831301134109b00260fc683e340f18371b82e300e343b1a0d8c058d8263006343d1a0e8c068de0a8c028d0e46832301236088c008d0f8683c301c370d86058680c343a181a1b02860486804343c181c1be060c0a0d0106870303036040c080d000687fd03fd703fa0dfa82fd407e83beb06fa02fa827d403e83debc1de80dea0af5017a0e7ac19e809ea08f5007a0fbae0f7407750dba82dd00dd61d740d7502ba825d005d7f879d039d40cea0a7402750e3ac18e808ea0875003a0fdae0fb407b50dda82ed00ed61db40db502da826d006d787ad03ad40d6a0ab402b5872d032d4096a08b400b5c3e681e6a07350d9a059ac06683a6a0d35029a049af804d078d41c6a06340a35011ac3868186a0435041a001ae1fd40fd503ea86f502f5603d41dd506ea817502757807507b541daa06d40ad580b50735419aa04d408d5c01a83eaa0f5503aa0daac16a806aa1d5506aa02aafc12a802aa1e55072a032a8295602541c55062a811502157002a0fca83e540f28372b05ca01ca876541b280b2bc1328032a1e95074a034ac1528052a1c95064a024ae089400950f8a83c501c561b140b15018a874503457c0a28122a01150f0a070ac0c28142a02150e0a060ae04140815000a87f903f9607e41be505f280f90779783790179413ca01e41ee583b901b9415ca02e41ce5c19c809ca08e500720fb2c1ec80eca1b6505b201b2fe1d640d6502b28259005943ccb073203328299404c838cb83190119410ca00641fa583e901e94374a0ba403a5e1da40da502d28269006961ea40ea5035282a900a970e520652812941148014b0f92079281c943648164be03241d25069281490249601241e25071281890289701120e12830940848104b00120fe283f140f88378bc1788078a1dc506e202e2c1388038a1ec507620362e0ac402c50e6283310131608c400c50fa283d101d17e1b440b4501a28751035140a8b04a200a2879141c880c8b829100914388a0c4404458211001143f0a0f840785e1b840b8501c28761036160584098500c287a103a170342054280a143908190b02420442802143e081e0be07041b05058280c1074160d040505048280410781707020302828140408380b060202028201400083ff3c1ff00ff21bf905fc01fcc3bf01bf205f904fc00fce1ef80ef9037c82be00be61cf80cf9027c823e003e7fc3ef01ef207790dbc05bc80de61d780d7902bc825e005e70f3c073c819e414f004f30e3c063c811e410f000f3c3f701f7207b90ddc05dcc07703b720db902dc04dce01b81eb9075c81ae02ae602b81cb9065c812e022e7c01703e720f39039c0d9c82ce603381d39069c814e024e7009c0f1c838e40c701473011c0e1c830e408701073c00703fb20fd903ec0decc17b007b21dd906ec02ece09d801d90f6c83b601b660ad802d90e6c833601367e08d800d90fac83d601d6436b305ac01ac875641ab00ab38256005643cb20e58065982960096438b20c580459e085800590fcc83e601e661b980b9901cc87660366702cc04cc806643d301d33034c054c80a6439301933e04980899004c87c603c6607181b19058c80c607467068c028c8246402303c33070c030c8286404303833c183008320819000c0ff4c1fd00fd21be905f401f4e1de80de902f4827a007a61ee80ee9037482ba00ba7f0e740674813a411d001d21f6983da01da436d20b680369c3ad01ad2056904b400b4c3cd01cd2066905340134f0e340634811a410d000d30fd407d481ea43750175380ea076a41b5205a809a9806a07aa41d5206a80aa9f01540e54832a40950115300540f9483ca40e50365382ca00ca43a520d280529824a004a43c520e280629e0a2802290e14830a010a6082800290fe483f201f270de405e480f243b901b9302e404e4807243d901d93f0364056480b243990199204c98232003243e920f480749c3690169203490ea406a4c0a90129201490f240724f03240524809243890189302240424801243f101f1381e206e24171203881d89836201624131201881e89f0744034482a2405103913064402448222401103e1383c201c2436120b0803098742034240a1209080109e1e080e0903048282008261c080c0902048202000270ff807f881fc437e017e301f80ef8837c40be013e3fc03e03de20ef10378057880bc61cf00cf10278823c003c70fb807b881dc436e016e301b80eb8835c40ae012e3c02e03ce20e7103380538c04e038e20c7102380438e00701fb107d881ec06ec60bb003b10ed8836c016c7c136003621eb10758035882ac602b01cb10658812c022c700580f9883cc40e60366305980198874c41a600a63c126002621e3107180318c146004621c3106180218e083000310fe883f401f461bd00bd101e8877403747e05d009d100e887b403b440da3056801688734419a009a38234003443ea20f50075186d402d4406a21d500d51e0550095100a887940394606500a51012887140314702280428801443f201f2303c80dc882e4407203b23e0d90059104c8806407a460e900691054880a407247064802488224401203e230788038886c4416200623c3a201a22051104880088c3c201c22061105080108e1c100c1102088204000461fe00fe103f086f802f87f01f00ef0837840bc013c201e187b803b840dc20ae002e1c39c019c204e104700070c3ec01ec207610db005b0f01b00eb0835840ac012c300b00f30839840cc014c380980718418c204600861801807e841f4207a01ba1f05d001d0876841b400b4304d000d087a841d400d4382a800a8439420ca004a18228002843e420f200721e1b200b21019087480348605200921009087880388703100510808843840184302100410800843f801f83f03e00de082f0407803b820dc181700270403821ec00ec1c0d80158202c10e600660c0980118200c10fa007a0f03a00da082d0406803a8306a002a08250402803c83839001904148202401c41831001104108200401f81f07c003c086e04170007030ec006c0816041300030387a003a040d020a800281872003204090208800081e1f000f01038082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc297e4c7c6474e227c98afe83572779315e9053487862679316fd06ae48f2611da16889ee4c36d42ffd2dc98f22835dc1a0a17590bd4834e43ff608070bad8236c2d7608670f838a484661122c98f78859142f360a5b0b7987fcc3f961e8b0b048361417892f4985e282fcc1855274984008a0441b012b498400830742ffe0aa50b5287e0c3ca208c3106082cd262930b5b066d85d6c15b61fc7053388f027493220905a94a92617260b530f7187e6c589309f3054d4d1263fe6171a9224c7bc42c8a0b930ff8836141aa223f105a94de264ce2171a93c4c5ffc3d6a170319c4c5ffc2f2a2d3106614b62613e61eaa9ac4c5ffc3f0608589cc4c2e4c2ffe178319308fa265c220b529744c7d2c13d63261052c4ea262de61e1a9544c30742ffe0add046e82a4c691333b106614922618d216209c44c5f6414f128898f6c85c8a61131f21042c482263ffe166b057585ab41ae9270986aa830d2761316850f744ac2615b60cda9984cf0043e49230985b2826527a1329f10fa54b42617260af30af985bcc3be6169b17048216c75e12e09860e85ffc3c36169b05a18c826127a0c929104c5bcc2f353c0985c98786c1a3616f30ef985e6c13360b5306318324a5fe30b830bff4dfc619260cb305a94efc616a61ff3052d4cfc613e61f9a91f8cac042cc61ee896f8c2a4c3eba099c92f8c786c73e316f30fa54a7c62de61e1b1778487c63be60d1b1778c5ffc3f060ab504614ebc619260a93063188bc63fa60b529e78c2d0c2f060b529a78c288c16a524f18ef9877aa71e316f30ef9827ac2f360d1b11704bdc6143a17dd14b849dc62ffe1f5f06ab877fc171e0b1f04ff879dc3fbe227106574a5c6107a1f3298b8c591416b217fe9f38c588c2c652e718b8d85b444ce31ff305854e9c6143a1f190f5e8786244e30db516384f1c613d6099c9638caa84774234611c38c582c161616f30ff9827ac2f36171b117049ec6133a3bb18b79827aa57630b8505a94cec65c62099a91d8c798c13393db18b1182a4a5b6316f30b4d4d6c62d3616f306e54e6c6123609f30b354c6c62c960a1890d8c289c10393eb1856d826ec2d1136b1856d822ea4d63179305ad8336c2eb60adb0fe38299c4ea233509258c79142f2616bb05dd85d6c2bb617070fe38799c3e4a081d0ff682eb479a13d3185ca8b4c61a361df30695494c62de61df304f58346c4263099d0b818330a5c631df3068d4d8c65a8216889318c27c43c8a179304dd8221c184e0a6719a885a243fda16c9067687c942e660bd297e8c2b6c110e1f2493e8c27c42f260a3b0f1d85d6c3db616bb04338289c2d120bd3067687fb243a30b95050c8bb462e561ff30f2549b465aa20adb19a84ab4618e61f249968c207442220a349e68c31cc17a52cd184f8879142f260ced0b6482f4c3e4a08670bad85c1a6ea30adb061349d463fda0bad15a8c33b417a5335186138299c7802081c96a8c28741a4e0ba706ae85a4c157a0d9290a8c34e43ff60c070bad82b6c19f615fb054c87a6244a30adb0bbd4f14618020a1d040e87f1c104e0c270bad8236c15b61e270fa382e9c1b261693055e83574134a0ba50afa4d64610021ef10b22836042c1208a106e485b425d2317ff0fc1830543dd208589548c7f8c2d260c01050e8269c2f4e175b0f6d82d6c3c4e1f7b06ae8f7043bd217191d88c2d8419c20b409988c20043de217e10ff0833426a23164505c985ffc4d822a6106614844666c216469f08c5c442c112e118ef5877cc10b5261184f8879142f2616bb063d8219c79c12c119a70879126823175b0fe34904611b61f469c08c5f4c17a52811860e82e4c2ffe0af311f08ee826fc30c1d05c985ffc11162aa111f0c5bcc3ffa080318c04d786170a085892f0c59142ffe26c104618c5842e8a1f9b062d827cc17e608cb0ba588d0245c326c11eb04f3862d120bd31a70c59c4188a1ec89c70c200468021ef09870c200410c233409fb0c5d5412a92f6184418330a6ec308991f8049d8611320a589db0c7e0c2ffd2b6185b48286266c308db041348d8611b608069eb0c30741726316104018c98443820b5298b0c5914183a0b930bff85d0c11861ffd1530c25cc16a53261860e82e4c2ffe080311904d18610021ef10b228ba841b020851043085b44684227a185e48582277431645060e82e4c2ffe0af30af985fcc2de61df30ff98786c10b60beb1b904ba863de2166114108d0842c112aa18b2283074172617ff044582a2c3d1616f30ef987fcc3c361deb052d8dc864d820b5304b9887041186232186c1826727a431ef10fff82fbc2c112521854c8366272431e510b684a48613e21e450fe4830a42d112e218b5d826ec2eb60adb04d38349c7b820d929e10c7bc44b820b929a10c59141b920a510b684a0862c8a0bc9068887b427f831f8304614bf062e7608bb0bad82b6c10ce0c2711e0cf0043fd93dc1850e827f415fa0d5c92e0c254c2c1139c18f7882e4c18120b5290e0c59142ffe097305818330a4d8316450bff879cc2f0608c29160c5ffc3f061e510b9a4d30613e60baa9260c2bc42de209711860c26c4168120c18f0d85bcc1b552f418bca87b4410ca1f109da0c59843cca179499a0c59841b012341844c821627a83095106c04b5062eb616ba9aa0c26744a830d8105f587fcc2fe5314186008287417d21ebd05a0820843e313a41862482072548316fd0b8c4c9062eb60adb05ad822ec68830b4104b882bc270830a671e0089e0260830c01066d822ec16821e71057849e062c7609bb061385f4417a209f10ff682074159216490b444a6063f0a168898c0c786c2e85218185ee878627d030c01066d822ec15e216f10f388ca063d620b409140c27c41af61f7b0bad87b6c2d760cbb0b44829c415e13f018b2285ffc12b21f989380c5914170a2b018bff85e0c2cb1230186008287419b6177b0bfd8301c1a4e1e190f8c87af41aba15dd069c858e43d620ad91100c57a416813c018f22890042f25340194008360248031773047982f4a500315f30ef982a2c2c11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1d0bff82bcc2fe616f30ff9878ac3c360beb04ca8330c11ba099c980ac2d4c438234849ff2c794415a12fe58f7885ffc4e9237e10461858245952171b06888d7963fe625e5858582b4273cb3d250fe74a79667b20b2e98f2c7f947a4921e5855a85ffa7dcb0c1d16328324c15261e6304918cb96133a22e584f582fac2de61ff30f1585fcc51cb30e1141c4c3962d36099b06cd85bcc3be60bf30579827ac2f360d1b05958c3847c71356585798222c12160b2b18b2c360461c22ca905ca822842da126658b4d8e3c413352a658f5887dc264cb164504bc8358c19252c658b4d8366c2de60bf30579827ac165630e114ec4be96149a31589bd2c27c43c8a2631056d822ec15e20cc9046487fb43e4a39a58b138576c190d31a59d3887c64564a09989752c23243e4936a584f8879142f260afb0afd8221c184e0a67054c826643e4a16c9062285fb416660bd29792c34143c893725850e879546a4a2b2584ee83572664b09b5064f48c965da216189e92c265443e20d2a9a92c287418aa16bd0f2a4a49615be084d0b6f4849613e208670f3385d6c2bb6173b0bdd82eec2d120a9106588252413da16f09c12c236c3e75282584f882d6c19b6175b056d85cec3f8e09bb0b788f1e4103923c58f4c836645b8b1fdd05414d7162de236b119a84e71658721e4494e2c30043f9a16f1057887fb418420b71064683152558b22710bff4cb1613f608db05bd4f31613e21793066d8c52415b61f6d04dd8299c66a229690b444dd1610021e611cbc4ed161926169b0b7985b2c1b9608d90f9c4d51612961f4b1bb04e5162f061e0505a94c51610021fa10530836025c8b2d39159c4d9167b8231e89322c5cec11760abb0bad82b6c2bb61e2704338309c3f4e39b89422cbd641b0130459b6c8b1c2408b0c1d0bff8ace42c322659046182864670b0cdd059e826727b0b17870fc38211c2eb60adb0f6d8789c10ce0c270bd38e6e26d0b0db50f8f49a1611160a8b0b79877cc14961deb159c85862690b098304ce4921610b634189c42c5fdc3bfa3f049842c576c164e3dc09f82c3004143a17290f9485fdc163217cd1182c35ec2ef61f7b0bad82b6c3db6086706138cd442f4e2c789702c582c1a1616f305f985e6c1856341905e24f016167a08c29602c30742ffe0af30af985fcc2de61df30ff98292c3c36085b05f5858646832099d066e8330a5bf3080104f582fac2de61ff30b0585fcc3da20b1106c04dbe615e615f30bf985bcc3be61ff30f0d8216c17d6341910984e3e6183a17ff0b05899642de617031e384dde61b0216190b6087b4256f30a1d04ed8d1e42bb61efd067e82c9c1ab9397986308360252f30af30b798202a42f309f105ad8336c2eb60adb0b9d826ec66a216f11e3cc31242d112c7998f487fb268f30b5b066d8c5242eb60adb04d38299c63d233509bdcc5b2c1b9608d90b9c4aee66572080099dcc5e4c17a6166d0ef187a8c3d9a16929cdcc28742f9a081d0ff68c7a45d730cfd0f7e835724d7316a306ae4eae6105a2ab98f5885bc265730af31e94836027973088b054585bcc3be60a4b0af98c2e614320801060e85da456c2099d11148360256730c1d0bff859f476313d3985f5826725a731ff305f54d4e6183a0b930bff87ff410061f42909cc59942f293e39860e85ffc6db234190bca82e54198608dd176c4f0e62eb20d76961cc5d64129d34398b0a83602487309f306454e0e618a20d80941cc20042f2a0b9514ec859942c2a254093ecc23741a7a099c95ecc59941b0133d98bff8df84502217431bc48d1824bb32c711ceccb6646db129d9860e85e54172a0a65176cc2854133936d9860e85ffc12fa0a7d04ce4cb6610020c1d0bff824a41a5217770fc18794418b216d11facc8a643e952f598fc8858226eb30801060e85ffc12520d290b0787f943f061e5105ca8316473e21e2a98acc5cdc192e2c710b174b9662ffe1f8305e7499662ffe160b058585bcc3fe6179b0b8d8c46268b30d550b1a4916618020a1d0b9487ca43c3120599a0c8fe6644121e2a97ccc59442da13799860e85ffc105e2c7104be829f4133a2d9984f5877ac17d616f30ef987fcc2c160a8b0bf98d1826d331fad1a4c49a662eb21e4e9d4cc5bcc2c161ed0994ccea24111522998b798582a79330949044888262693316ed05f6492663cd20b409c4cc36b43dda0a750b46482662ffe0c4304a485a4410e9271995f48cd4276330d7d04ce4ac6616820969069c48c662ca216089e8cc5ad42ffd2d19865a85ffa6a3316f304f985e6c123631199a0c8330a42330adb05334f86610ce0bd2970cc2ac42de22a1911b087cea54330c01050e85ca419520a38960cc31941b0134198b2282e4c2ffe1e7315304c0662de6095a900cc5a4c13721e3897f4c2564105d37e9860a836024fd31dd90fdc4efa63c660d3895f4c2b6c3f0d33e98fb682f4a47d316f1057882ac462d135e98bff82ad43fca32e904614c7a62f260d9304c9824cc6dd31fb305e949ba63c8a1f2505ec87ee265d31e1b0b7987cac1b560955059a493a613360c929c74c5bc46d6238409874c576c164d20e9851c878e414d21fa29bb4c30043eb6080705a085f0417820a389eb4c368c19061f329ab4c7c94108a0bd29cb4c248c133929698fd682f4a62d30a710b44485a6160a1f249f34c79ac3be609aa9b34cea24198526698f6e85fac3fd616f304f985e6c12363cf09a34c3004143a17ff06218336c1176177b060385c9c16820c690f5887c6474e21e190fb882ff41b7215dd049c4a6a613e21e450bc9828b42c5a179f0fd7877b43ef237511f4048aa63f9a09cd056f4b2a63de2164505e4837242c1128a985c985ffc3fa616230661836d415bd2729856d8fa027653173b0bad8281a66532fc1057848ca67c5208009e94c2004183a0b930fa5827ac133a326105018f8a661120a589714c3074172617ff0ffe8200c16853229849185dd2445309a90b0c4f0a63d560aeb055682752485316190ef98592a50533a7106ae4c0a61a4e0d5c9014c5ffc7a62) (ReplayFast.packedGroup 6 0x8db0b5d87cec3e0e1689175282bc266fb09f10f2287c147cfa0d9904fd8236c3e76082710bece9042de13e7d84f887e242c9216f1040e8dd441175327d8b7c8791244fb1ef90f224f1f62c8a17ff0fd288ef4132a097306958b8c46b793fbd92f08ea246a8937bd84d687bd417a61fb30b494cef67f1a0af091dec7f944d7a314c96dec3414139d35bd8bff8c534737b1f0306614a6f6100217ff0fc18c7946bd216651ea049af640b209949d5ec80f411852abd8b2283074172617ff0b6187b0c3bfe089306b98d222617b16450bff835cc5e2a0cc29b9ec20746c8a1fec9d9ec2b6c2ef62458999ec30742ffe169b04cd85bcc3be609eb068d8330c118617031a424b8f62d3e16cd0f8f498f6183a17ff0f3e831f41339223d86bd89162787b08db06b34b0f62eca1ead061a490f63f8e081c9c1ec7914190a2e5c981ec2e0c16a5203d860e82e4c6bba0b530bcd8216c2de61df30b4d877ac57aa0c929aeec3074172617ff0f41832cc133a2f5d06494bb762c8a0b930bff87d2c2f360b530bc182e1414b12cdd860087c642e3217c111004a376172626690bff483762c8a0d7906494bd765b6209ea9baec5de42bad275d846c822e276bb164b0b0c4ad76183a0b9304f585e6c7cb92d5d9a0885aea6abb3cc504768c52272bb1e3b13e887b6c135a21b09f2ecd3c413392e5d8fd687cca6cbb0d7b0f0c499762de6349d0bbb4a976172617ff0f0d85a6c15260c930611832cc3e660d0305a14817676220c009fcec79142f2608870533890743e492b9d847c87912673b0bd3062287c927b3b0b930bff8222c3d1616f30ff98786c2d360a5b1bf88230a6d3b0b9312f685ffa753b0b930bff85acc13660c9319d88230a693b389d05c9492761532309c9c4ec7d2c2f36218c984ecb4741439209d8bcd8fc76751208c2978ec2af41ab9371d8aee858e24e3b16f31d8ec582c2da12b1d850e85dec1a4e2fc89e8ec9f243e312d1d8bd48c6926a3b0b93044587a2c2de61ff30b4d8296c15260c930b118e87614c60b52950ecc3b4603a281d1e0ec59142ffe341d84ac85dda483b088505e94e07615b62f0c940ecf1b46099301d8bd08c5c443da27ec97f6c34146fdb17a904cc49fb62eee33ed16548cb6267db0b930bff8222c7b1a16f312f6c786c2d360cc30fe982a4a43db0c0104f885ffc116a242d1f1682d0419b60adb04dd8299c2d123c0115c689ac444d930ed84f8879143c121e8915368289478020867053385d6c15b6173b066d885b472db0c01057085d841681216d860082ac43ee23ecd05a0884941aed2a6d8f228f0e468d9226d865a87fda78db3c390f224b1b63c360cc29a36c59142ffe177704ac8c1342f423dad046687f34139a160f05fb8303c5faa2ef09ed6c30042f2632ad045a890b47c5a0b41066d8d8b462920adb06398eab614ce2aad94b48cd42655b0c010f2282b843bc2176105fb82d0416b60cdb0bad82b6c3df617070fe382bec14ce0a991a9687c946f9a37589a96c7bc43c8a0a850be28cc34601a16089f16c5ffc3ec2282c9b16c27c43c8a0b5b066d85d6c15b6170719a88d0b63c921f249216c5ffc2dc2282d86da82fda605b0cc305498324c5f9b0cb311784df3613e21e450bc987924190a33e905f64f7362d1216bb04dd85d6c15b6173b066d8a532439b0cb105a04fb362c8a1e7115a64db36156216f09366c30042f2608cd1e6282d04196216f11ae285cec5f821fad0bad87db47c313f4d9bb4825225e9b0c01066d822ec54ca0b4095a6c23dc12e209790b0782ec43ce23ab492a6c7c942e0a0bd294a6caae41681314d85c985ffc3fca09950f15834ac2de61df30bcd8346c16a60b8304614d136152615d90f4d827cc1395304d8bbb8f4647d193f8d860082f442fa20ca105e082d02571b17ff0fe682ad417ed3d8d85c98322c3d1609f30ff98232c14b6218d984682d4a7d1b1ef104f88c7d4761a3eb50f0d85bcc111616090f4485a2413760adb1786835da611b16450bff85e0c6bc12f0d8f22834142f5223009d86c5914581a17fe9986c5914172617ff0528837243f321f4b046585bcc13e60a0b0b058786c3f360ad1066189b0416a61f030f884b0361b0a0d510fc187e644be208c29806c2e4c2ffe088b0f4585bcc3fe61e1b052d8330c4d820d0305a987c0c1aee1ff70f488366263eb0c01133a85e345eea3c0104338299c2eb60adb0b9d8336c15e216f10638859c41682160f04d882134181d2f759f5a8786c2de61f4b1b5a8ccd42c8a1e45054285a143e4a08f713948221a62eb164505c985ffc178a3945042c499d62c8a17ff1db08230c3c360d1b0b79877cc3e96099b1ac482a141a8a0b8505498bc5418460c0f06d88b722676b0c01057885bc418e232809adacfad43c3616f30fa587e0c3ca20c589f5acff042ffd2eb58b648f2d26d6b1e450682835da756b08f719328358c6b620cb89e5ac27c43c8a179304648311415e2173b045d85d6c15b6086706138ecd617a609ad05f64ccd63ca23f00919ac2e4c1aa6179706db8b8a4197e0d1b156a877cc2cc21665069585e524c6b0c1d0bba82c4c14ca23b0911ac5ffc5faa08c3066189b0467aa169b0b79827ac2f363d6097eac346c5e2a1df30531893a257ab093d04ce4cf56183a0b93064982a4c1966093d145487d74592931d5840085a6c13360d9b0b79877cc17e63564956ac20043c360d1b0b8d85bcc3be61ff305798222c1a560b0b18b24fd562c8a0c1d05c985ffc3ffe08c30661886543f261e8304d9832cc1926169b0f4d8266c1b3616f304f9877cc17e61f8b0b658372c13d61f0b04e5859ac15d6090b059585ba4133a0ad1053287d7419ba17030462826542d5a1f7504ba87cc4141a09d9055c83362432b0c1d05c9892542de6169b064982a4c3cc6162304918b25616a62e1104ce49256183a0b930bff827ac2f3630149f8ac2f741ab92f1585c98786c1a3616f30ef985e6c13363db105a94b4563e4216d09a8ac786c1a3616f30ef982bcc1a5628e49f0ac260c2ffd2e15965485b426c2b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010b22830543fca0d810b3285c8c16260a9304bc87b8a71d71645060e82e4c2ffe33e31085835cc45163bcb1dd585e6c10b616f30ef98286c3c361f1b0b4d877ac1186346b04ce8e94c11ba0b030fae825e416260cb318a68e24a68d70c1d05c98587457560d3d049e82c4c3fa6172310b98220a77573dab1d554aeae2c8a0d7916848c3827b5708010bff82054130626d30461826543c360ac10b798c44c3e563f609d55c2004183a0b930bff8d0ac4da62b7304618dd143c36091b068d85bcc13e61df30fc58252c3e960c6b04f5859ac1336099d046e82c0c3eba099505a982c4c113217210b3185acc74160d811748823042eea162e9a15c2e4c2ffe27cb060e8c0ae133a0beb0ff985fcc61c137cb9b0a8c3824f970b03181e4ef2e183a17ff1e198952c74962acb04ce827ac2de61e2b0f0d87c6c2d360b950461880cc3fca368a9565c3074172617ff106589b4c11860b95048d8346c2e7a29d29065c3074172617ff069e824f43d060b9505a982cac3fa60bf306cd82c4a4a9717ff0bcd8216c2de61df30f158786c3bd6264b9ef18230a74970c1d05c985ffc5f160b950f1582cac4da616f305f9827ac1b36270b04ce4be2e10020c1d16c5878541a7a26d315b98af642f292d8b840083074133a09eb05f585bcc3fe61e2b0bf98ddca6d17164505c987e4c6d3a0979174948a2e48162d329e45c3074172617ff1185826543f4a1665053282554133a31131385c7a0c127a0b530b1182c4a46170801060e85a542e420d8106608f4cc12461edc9085c7afc75e60a651cf98dfcc2f293a0b8606831d2541717ff0579857cc2de61df30f0d8bfca481717ff1870859842be62ad50ef98bfce490a0cc29bf9cc3842cc215f30bf98adcc55aa1df30ff98d7ce10b60beb17814e7ce3c560d2b136985bcc3be609eb0bcd8346c5e053af3860e8cecc76e6099d04f582fac2de61ff30f1585fcc7ee620f3987082e527ee7080118708ddce2f2a16651bf44edce102a3d7295b9c5ffc15e633d30af94f5ce4ae60b951f0a89b4a4ae717ff1d398598455aa28a290b9c5ffc3e061fa504ca8f64c4da53a73840085ffc683216430fcd8216c18b626d304f9877cc17e6099505d5857cc15561fa50b3282554542533b3860e85ffc5d6634190bcd8216c2de61df30f0d877ac690a17429759c30742ffe0cc30f0d8346c2de61df3057987cac13d60d2b04ce8eccc102a09950fd28599412aa3e1518894ecce1002202919c48785457b13d33840a826725a6708010b22830742ffe0d730661880a467121e1b0b7982bcc13d6081504ce888ce3cca37e89e19c30742ffe0b03046e87d742f2a2f131369480ce2c8a0b9305a9880f419660d790b9182c4a67a716f30ef98786c10b634d29ae9c77ac4ba71df3042d8c0f253a709f30ef98226c13360b13106e8944a4da717ff0f15834ac2de61df30bcd8346c69a7341904614934e3e820d809c69c9e0471d20adb0b588336c1176395d19de49d4e2ffe3c091d5e4ad4e133a203d1f8e827aa7aa71f5d16a9c9a8c15253553860e82e4c16a6369d0b79827ac56ba099d05498cec443813a53860e85ffc2f36085b0b79877cc3c36169b0ef58b7c41985305384f887914135a170505f68d7143e4a1f8511c185a22472736b105784f64e183a0b930bff834f43d0609951fcc82d4a4327099d1dd8878aa5d270c1d05c98e24c133a15eb0ef5827cc3be60a9b042d87b8c6a253893860e85ffc16061f5d152482c4a5e270b930f1582cac2de60bf30bcd8366c16a60cb305894d44e45e20b129289c7f4c2e45391384c182e0c57c53113840085ffc11861e1b0b7982bcc1b562a1386c082484166922138fa48582278270c01050e85bc42e761f3b0bad8236c16b61e270eed82d041aba09690b104af8e64460b5299f1c2344558a30a29ef1c30742f2a27d905ca4978e100217951b7187b04753209ea9f71c26743d060b529b71c2004183a17ff0bca82e5476821ec104ce87b441a7a0b0b1a248230a61c72da30b308ed8c2de6088b16548b58a76c717ff0f158786c6d3a3b411d5e4b58e183a0b930bff827ac68c61795069582cac3be60bf3068d8366c11860c930549832cc127a2b5c9a31c2004183a17ff154487b04133a1ed1048582c2c3be61ff3069585c6c172a0d3d04614b68e183a0b930bff8c75455aa0a9306618230c3fa61f5d101e49a8e2ffe169b04cd8ca8e2de61df304f585e6c1a363f029251c5ffc781228a384c18230a614709cd10a1822bc54463b2305478c80a76473523140182b6c184e26311f7e87fb26a4709f10b448a0942d7609bb0bad82b6c2e760af10b78826c460452a2386d88a70a64470c1d0bff85e6c10b616f30ef98786c3bd621309811c30042c8a17ff13b887ddc1ae6304105a08373c12e235c29ee1c5ffc188625c29ae1ce70c3c5d25c399a182fb2738730e519324a70e13e216f10b9d87cec1176175b046d82b6c2d760d47043387d1c110e0947061385a245e8609f10b6485cbc79692f438f2285ffc18861f2511a18cd0e3d5a087491a1c5e4c17da0ced0476859d417ea0d331f7e82f4a42870dad0b5885bc42e761f3b045d85d6c11b60adb06a38219c3f7616870fa38251c184e0bed040e89e0c2e5e238293c1c28742f260bc30fe182fd2470717930bff8310c4d0616750fb68df3417a60949043a82f546d070ba30ffa49a0e18020a1d05fa877d4107a388304a487f0417aa1de49c41c2c143c89288384ce87a0c118520839a0c8fc0e11862f03860e82e4c2ffe0b83180a4ac0e2e321fa90f5082d027a0709f1140185a242d760bbb0bad8576c3f8e1e67040e87fb46f7a17929d01c7ab413ca1df49901cecf44c612203850e89ff42f252c0384f88269c57fa36309c01c77a41ab9280386008336c11760af10b78831c4618127fd85e185f0c2d252bfd84f882e9c3f4e0adb0aed8309c15761fed066482bc263fb39bd05a9487f67b821f189f7ec5ffc3cda08ed0bdf87f942e5e30450fc1879442bd634c10f9a493f613e21e450f7d827ec2eb6) (ReplayFast.packedGroup 6 0x99d04f585bcc14d6169b187b82c4c2e6e1e770f5685d947b0a33510f2a8d49415b61efd18144923e183a17ff0f0d85bcc13d634849f87c268416812f0f8f22830742ffe0a95122b879dc19e6357704ce827ac2bd61deb0b79827cc3be60a2b0f15829ac3c360d6b042d8330c1186227d157b85ffc601e1f031cc487b5a601f0b930bc9834dc5fe20b530be98c3dc2e6e0b650f56826541b6216f10b9d822ec2eb60adb04338309c3fca0bd305f687db4116d2af785c987d343d9a08b70b9b8c3dc16a60cb30f598243261ef0b93061987f4c16e92f7785c18ae6a6eef0a1d0bbd8349c174e2d371ee0835742fc609929abbc79142c7a1ef90bff888dc19861e1b068d85bcc3be61f2b06d5825ac10360d2b04c18e1da68ef37b7061185a4a70ef082d1d9b82054132a1fa51f5b85cda6f6f09f104d382e9c3f4e175b056d8576c2d760c27055d82fb415e20dad18b4486de46ae16e29f5bceadc5d6f0cbd166b8c75c2bad3ab784318cada556f08b90aeb4cade3d460db10b4985bc43f4e15db055d4e2de2d720d45065c4c2de3fc60d7105c682bc46e6f0cc70bad85cea766f0955040a82cd4466f1e510f6b4f4de11c60d0c969bc287443fa3dc1061e8364a526f1fe30f5185a4c552217a704fe829a43db61f7b0f8c4c8de6ea20bec911bc2e4c2ffe39571f0a89b4c11861e1b0b798372c3e560dab04b585e6c16a62ed7045b87d342c8a26d70aeb826142ec616b918ebc33a43dad21d78fff85ab4442d2ed7850a82d8c1a1926d785c982054132a2cd705598fd8412692cd7850e83434116e1fe306b882bc42e760abb0bad8576c3c4e1fa706ae85a8c2d252357860e82e4c3e7a16b3042c87b5a72af0b930bff87c0c18661fd30bff8f8544da608c3048d827cc2c56166b05ba82d94474d2457860e82e4c2ffe38e71e0b8de5c430e27529bcbc591412f20b7906bc89a8c172617ff138b87f4c412e0b530f418230c3c36091b0b79827cc3f161f2b06d585bac13d6081b0b358226c2e46081510b982554734d20978bff85e6c5e2f16f30f0d8a28a4e2f0c1d05c985ffc1626093d0b9e8318c4da608c304ca8786c123616f304f985e6c2c56166b05a987c0c1866221785ba82d92782f1645060e82e4c2ffe099d04f5877ac2de61df305058582c14561e2b05358786c2d36085b04618916c2d8a22e70589832cc16a61f03061982dd43e220b650568878d4132922e785c985ffc3fa6303c9a73ce66c3f262b7a9c73c7914183a17ff06618786c12360d1b0b79827cc3be61f8b0f95836ac2dd609eb040d85e6c2cd60d2b04cd826742c7a32670f3c8324c12c6375c9933c7914143a3fa705128f00414ce0adb06938357414d223009fd3c5914470e097905bc8575c474e08d11ed348e9e102a09949ed3ca29c3f4a0955040a8e69e172617ff19538588c12260b530f41832f415d21e51059a4ca9e183a1fff0589898d4127a0c630bb6824d2514f1e450b9b827344d8e3e81042282b6c110e2b278f928341415ad2327860e82e4c2ffe1fff0b0e82d7411a23cc706618786c123616f304f985e6c2cd60aeb0ff58796c6f8e0add0532821942e6e0cad1363858cc11660b529be3c28746452173704e6836c44d8e16f1045985cec19762b5d0bad87b6c3dba1e270fbd82aa4505126c78bc9827341b623e811e2385bc2798f1e45068182b5c1a0a17a917868c31e15b60afb0afd8bd1e153209989ba3c2e4c470e399b045987e4c56f626a3064982a4c14c616630491822dc2bae173706a685e4c11a20d7106d88fa0415e23c47856d85cec3e7609bb043d8221c128e0c27053385d6c11b60bd306a385a1c3e8e305291c3c3074172617ff0b0e89d4c3f2617d317838861e3e061fd3061982a4c3d36099b06cd827cc3be60bf30b15859ac1a360b2b05ba8230c16ca0d3d04ca4bc1e183a17930bff8310c198630bd048d8346c2e6e09f30ef9858ac1a56099b064985cf412c61e6304ca8575c116e0b6506a682d5411a20d711f4082b6c128e0a6705e987db410ea33289bfdc27c42c8a1e45060e85e4c2ffe3ebb040283014140a081704fb87dbc183e0a1f068f85c7c3e4a0d730b838221c2eb60adb05038789c2ef6237b107d858747cf520fb85c98e66c3f262b7b11458f54c18392b7b860e8ad4c2ffd237b8b228287412f239bb0b578357468d21de90f3887ee27cf70a1d05c9858f41aba39bb168489d4c6d3a16f3044589eec3fa60a9306cd82fcc16562ca918708978c5b4527bb860e85ffc19860d1b0ef98266c1926173d1870880a27377164504bc85abc779234689f5dc20043de21645060e85ffc54b617e10ff0820441822179705008355c1ae637db0b0e888ec19861e1b048d8346c2de609f30ef9858ac3d560d2b04cd8c4ec1a8a2fda989dc307417262753064982a4c1066173d0b1187b544611223b8b228a0ec2d8a0d4505688ff6c2c15283b85c989d4c3fa62d529fedc5bcc5fb72e890ef34df6e2c8a17ff1d6d8996419861e1b068d85bcc3be60dab04cd8876c2d8a0ad090edc2e4c73360c93065982acc2e693adb8b22830742ffe3f5b04ce827ac2de6160b0f0d82b44118616c5122d4fd6e183a17ff046e82c0c3eba164505c985ffc4d46314d058982a4c2d8a097905688e24c2c160b83055985bcc1b561734952dc59142ffe2e1b0b2f8237c1ae6385a922dcda744079385b8bff89a8c4f360983040a89b4c56e620f293cdcaa6c673637ca95cdc7c0c16a5339b8ff28b66c56e630e096cdc5ffc1706299b18704e66e74a6355294cdc2e4c15e615f3150585bcc3be6368b1d4dc216c16a52a9b8bff89c6c1706289b060e880a4172a3c3310c94a26e3fca2d330b228ba4c4a9609791aa949c6e10020c1d0bff89b4c56e608c30bca82e543c360c150b798360413d61e6504ce4b86e2c8a0c1d05c985ffc71d61ffd040187874163a0c530b29827fc2e860d730f0d8246c1a3616f304f9877cc15e60c9b044d834ac133616d91cf5497ae43d608009cf5cc3842f2a36eb05ca487ae59522ad50f6087b426dd7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb0bad87b6c16b61e270fbd835742bfa1f190b8c859a444014aa1850e82e4c3cc60c6305a985f4ca4427e212a509b88415e154a18600827c48e427f210bd7879c414e20b412850c208419623eb1158e5fc861802668104b8826ec16820adb3390c20845639472184f885e4c16b60cdb0bad82b6c2e0e1fc704dd8299c17a645210bd787db42ce265219e3c82fb28a4309f10f22829c4108a1689042487c92a2430845063c82f643e497e21850e85bc4dc43173b065d85d6c3db61e270fbd9e88694420d5cad10c7db4162a0b8ca510c57f4e4430a690f8c5488618021e450bc9836bc2dbe0d71057885cec2eb60a0704c38331c10ce0bd30fb682114171a167906d082252ff830a951bfd57f063c26738105c991e04c68227bf05a985f4ca18257412d609cf06f18243c123a082bc287830c0104f887a8418e2168906248212493820adb0bbd8349cd3833dc10b8c527063c8a179304438309c14ce1f251e6882fb2dd830801060e824f42e7a26d304ca82b0417295ac18fff8277cb982163d04719d104a482774106df57306183a1fff04ce827ac2de61e1b1778834baf1830c011f6f8264c15fa74411940543062d7609bb0bad82b6c134e6f41b3a08bb3a9e8316f13ba0d9a0415e15741a3a085bc2ce830afd04c951d062e760abb0bad8576c3c4e1fa729a0cf704132563418600830742ffe48410b1e824f42e7a2ecf046189b4c15b609bb3a20949042de20af1272082d043ce20daf0bf3883ca9c8309f10ba0832c42d120a7106d785f9c55a96a418fff8365c41e609dea920c28742e760abb0bad8576c3c4e1fa71d675d106143a0b5b04ed85d6c2bb609a705938eb3a90830c1d05c985ffc133a09eb0af585bcc13e61e1b054d8230c19660ae2a3c0c30742fe62b730ff9824f47a7173818fff8a4fc48fe0adb04dd8221c3d8e17c706138299c2ece3aff0b7882bc4d5020d972a405c60614e22fdea8c0c3074172617ff13df8238c16a6099d0f8195a066cd209eab340c300413e20971101f56a065fbe0b40b540c300413e21e450bc98b1fc176a2cff05a0831c412e273010b445520610020c0104f891004ba024f0105a085d0419620d810b448adcc11920cc918ff53c0613e21e450bc987ffc18e209710f3885a2410de730186248212417da1f253e80c31cc2dd95d0184008300413e21e45060e82e4c2f261fff13df82d4c2fa60bd3390082674127a08e315b9836042e820b410638825c42d120dbf06248212455a20becb900c2004180209f105f587fcc2fe60d810ba082d0418e26401855885a2288030c0104f88788416820cb10b44829c42ce208c90664830742ffe31ff04618786c2de609eb04ce858f453fe27bf05b185eba53ff2bbf05c94c7fe172617930b41832cc14e626ff9c0882d4a75ff0abb19bf8576c19fa1fa704c94b3fe13e21e450bc985bc415e209b1065885a2411920cc90f9282fb456ff17330b364cdfe143a173b055d85d6c2bb61e270fd3835743dfa099290bfc31443e693e7f860e85ffc2f36085b0b79877cc3c361deb15ea8230a58ff09f11322896ba48ff0a1d05ad8276c2eb615db04d382c9c5d72099293dfc7d8c2ec620de95dfc2d4c2fa637de91dfc20042c8a0c1d05c985e4c2ffe099d04f5857ac3bd616f304f9877cc2c161fcb0f0d82eac15160cab042d8330c11862ca905a9828cc3e061683062882f142fa609550b6882a1417a617210539879b41a69393f8fda8e102527f0ba71767833f413253e3f8b2285a142cb1363f8600827c410ce0a670f3385d6c15b615db0b9d8336c177616f10578880fe1682167117efc32c42d1137df8f22828742f261dfd1f6f8264c3d260b7305e98299c15b60d27158e830f41ab93edf86008269c2f4e1fa70bad87b6c2bb60b5b0f1387dec15760b4110fe820842de130df98a28286241bf0c1d05c985ffc133a295f04f5832cc7e39335f8b2285ec43d0a37b896afc27c42d7623c913084e57e18a20b3494afc3074133a0ce31624857aa5cbf0963188f4d97e13e20b5b066d85d6c15b6173b04dd85bc415e216b10b3885a2250bf08010b3082e542f2a1e350f60833424f3f08010f7887ffc10620c310518858c410121f57055b87adc176e0c770b0082c042be217f11787878dc3f9a2b9d0f228b87c19e63c010f3b8219c14ce175b056d85cec15e2231f188f8d47c663f26a3064948c7e2c8a09791f408575a6a3f09630f318575c1ae208b6988fcd39c1725211f8f318298c73352e1f860e85ffc599e08c30f0d8246c1a36171b0b79827cc3be61ff304a587d2c1b960dab04b585bac13d6081b064d85e6c12b61e5b06058266c1616099d0b1e8c6bc17262d6f045b8adbc16a617d313b7879dc49de15d718eb8e2dc2c8924ef8bc987f8c59ae2ecf0bf282b6c616e0a6719f449dbe2c8a396f06494adbe17261f931f378d5bc3ced2d6f848a834326adf164512518e5be2d8a0b7918b7c3584466e16d09f37c27c42c8a1e45060e8badc2fca08bd15d782ecc150a09850aeb87f8c616e2ecf047682b6c1376088706138299c7f9d2baf85c9879b41b6630b70b5c8575a6b5f097105a0496be2de233510624898c2635f0c1d043185cf4755e3dcf1be78a0ba755f0b9305da834dc415e1763055982d8c18c61f350f2883264436d20af84f887914172617930bff82d4c2fa61f0314178798c11c61e0d0f3b8575c3cda2ecf056d8221c3d8e0c27053382fb417a60d2d042287c942c0a1e490b198d1dc2cd9282f8fff85db4466e1f349fe7c7c946f9a16889be7c798c3c1a1e770f368bb3c6ea21fec9ee7c5e4c11660c630f3b8bb3c15b60a6719a88a5a44c612ecf850e8349c174e3acf86ae8264c2bba16929167c35742eb61e269667c3074172617ff1e27824f41966099d04f5877ac2de61df305358786c10b60cc305a98340c3e0630f7069b85cdc176a214f8f5685d94103a1fc7041385d6c11b60a470b2389c22789f17ff12478330c5f1e0c1d0bff8d214172635d30bff4be3e183a0a1d05c985ffc3e061fd3069b82ed47c2a) (ReplayFast.packedGroup 6 0xc6306df82d4c1ae217d3057885cec3e76175b046d82d6c140e0d4706638789c10ce08070b3c8357417a617b304c682e3414ea0da10bd1836c456315d498f2285e4c3ee60b7305e98219c14ce175b056d85cec1af60cdb06939f92415e14149b8c08c102fc931fff04679b926180221fd1ee08ac0aac930c1d0fff94124d8920d97057f830b4159a0bcd04ef836fc117e45b119725b1263c8a0c1d067987f34119a09cd06ab831fc3fbe1ebf23688cb92a0930c1d0bff8784c89c26e89049e85cf43cc608c313698786c12360d1b0b79827cc3be61f2b04f587fac133649891e0087f34119a0c67053385ebc11b60adb0b039d42293131fff06cb836fc199a0b4d04ef9c2c4117d6e8984f885914183a0b930bc985ffc3ffe099d188f827ac2d8a16f30b058786c198608c30681832cc16a617d30f8192c24147e08cf04378bc342f520adb04dd829ec2bf60a6705cc82f4c12221e910bd985a2415a20a710bc887b2296133c010fe68319c14ce08db056d8581cea122f0d04275d426ca121e711a34594262cf215e917a65e4263c8a0a1d0bc987ffc3cba0bc3041182b4c2cae0cff23c0833cc17fe44e10f379c8243f9a17df11458c38477957209b6048798c10fe0d7105788eca418f16c0984f883074172617ff04ce827ac2de61e1b1f408330c11860adb0681832cc137615fb05a987c0c3d9e0d3f0bd4931c417321ffb040387a442eb608db0b4482d6c3e7633b4aef8c3074143a0b930bc985ffc3ffe58710f2e82f0c10460ad30b2b833fcc8e26a7138788267413d616f30f0d8330c11860d03065982d4c3e061ecf069f82ed4c9e20bff110182e9c58060adb0bd68309c103964f18f22913843cde3e810bd483414618d70f18f78827c43c8a0c1d0bff824f43e7a08c30f0d85bcc11161f4b28b88880c17fe44e10f31879bc10fe0d71057885cec2eb616bb0503831e4150a1f850b44822bc3d12165906a885822a2e30c0104f88269c3f4e175b0aed82d6c2d760abb0b7882bc4cd027c71043f5a9c62fbe2a5b11018369c11b6080736385f1c611c667e10f375b1c63d9e4c718f2285ea41a0a1638b238c7f34105a7fc10bef561c63ffe4a3130989bec415ce170f0fe6820b45c3617f6b7d8c30742ffe1fff23c094cc41b2e6eb1057f830b4159a0bcd04ef836fc117e45b104ce827ac2de61e1b046187e0c1a5d45b1840083074127a173d376089b4c172a099506c087e94124235e8b758c30742ffe1fff2270821bcc162093d0b9e8798c118626d306df8786c12360d1b066682d342de609f30ef98277c117e1f2b04f587fac133670b185ca8f6ac791560b18f2283074172617930bff87ffc133a09eb0b798786c11860cb305a985f4ce26208cea998c7914172617930fe682334105a6c913fe0913841b5e16df053182d4c2fa6094f3898c341485222f0cb098c30743ffe1e97053f87f34119a09cd041687b7c137e1f3f05bf8798c65c94a3184f885e4c3ffe48310516858b41a1e0a7f05f68309c15b60ba72c188fa043f5d5831a2709bd0416fd4831860082e4c3ffe5f51057385c3c188250d1067b913844f7e178f05a985f4cc7a20af1065d87b6c3ef62458b1e8c27c4183a17930bff9cb442fee46d104ce8837c13d6080d0b798786c11861683122c835ec2eb6093b043382d9c16e20bd304648332414e546d1860e85ffc127a6ec1156a8230ae5a309f1054a9c344a9a208e30f07859c42d1248d10b5d5534641be5181040782ed4710958d185e98219c91a3175b111e5c346fea21e44a868c791448b222813fa8c2c145c315f51850e87ffcbf827591057f91e0489c2086f2b2882bc42e7608bb065d85d6c15b61edb0b5d8281c3c4e0867044387decb8a269510b1e9e882d2a309f10f2282874a0a216890fc2831e42cf21f250eec877a47a39565184f887ffc14e20d7106df8798c7d020adb04dd8221c14ce50510b445714613e20af10b9d822ec2eb60adb0b5d8219c110e43910b4492e44a0a31e45060e82e4c2f2617ff04ce827ac2de61e1b05828230c3e4a0cb3042289bfa97230c1d049e85cf44da66a40a1c8c79143ffe1f850f9283414119d7591860e82e4c2ffe58e104ce827ac2bd616f304f98786c15360cc30461832cce9226c912270932443c8a0b930bc99ff0416a617d304a7834147d024291856d8221c14ce3568b648dff043fbd4c919bfd836bae9231e4505c985e4cb8220af10b9d87cec1176175b046d82b6c2d760bfb05038371c10ce0b6704038221c184e6a110f7182034bc220b530be982f4cda220ad92a708213ada2309f10f229e444108a168906768c7faf22309f10f2285e4c3c12411105e98211442d141118bc985d4c6d315e118f2282e4c2f2617ff05a985f4c3e060bd328909ef82d42344e13e708837ca3020b3f05da82ac44c615c11acf09904489c217ff0fc1832bac8230b930bff82d4c2fa61f033ef093f842d7609bb0bad82b6c1af60d27337053f86180209f13df099f8614e21e712d405ef8613e21e4505d78213c15620bb506828de942d117de184f88336c15b609bb32d082ebc15620bb5135885a22b3c316f10b9d87cec1976175b046d87b6c16b60bfb0f138201c3ef67ce13370c3004143a4a2106ae8e9c42dfa17190ef487a844932084ebe70c791416720ad922708273ca9c30d050bd4828e289c3164504bc8b97ab1c30c0104f882874172617930b1e9ff04af42176304718258c16a61fdf063f85f4cdcc2167104b8951846c7e16f105e985cec3e7608bb0fb685d6c11b60adb05ad85aec3c4e1ddb061382d042d120d5d05f6859a42dca16490b105b98618020a1d0bc982bc42e760cbb0bad87b6c16b60cc70f138219c3ef60d5d05e9857f4b4421f193a30c59a4168154618600827c42f26167104b8926846c7e0b4105e982d6c19b61f6d0bad82b6c3f8e09bb329055e8617267fc1255087f7c12de51a10b7882bc41ae20a71063f82d8c16a617d332d082b6c93423040b2d0c5e4c1376088705339148417a549a186009428413e151a18600828742e76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x309d046755fe6e3d208b53dfc51fe6171e6f58bdfcc59142f260979367c8252417da49c1063997be4ebf20a99184e85b3aebf30c1d253c90be4193a0db706379ff049df215df33bc82a64727e309d06c857be61532309d062753be618020a1d0bda85a447ad21f510b7682d041aba09710af487c54174142f9ac7c82a64613a164eb67cc79142f261fad06d682f4c108a0ad91074563e62f26094905f69270418e6597929bc9ff04cef25779064887ed4129d5779924e83642cef30c0105c085f046ed20ad90f5c87862e6f30d1506c654de610021ef1050e820c42c62279f0aeb82d7459ba0d5d0b7e88c9c3c6d59798600828742f6a0bb50b4887f542dda238305a08e0f41b460971053a835743e2a0d8d05098575c99214a7984008307412520d29067385d5c15ee6c798f878c13298f30801060e87ffcdf720929069482ca419ce1757057b82c3c3e1e168f0f008a874171d6fb98bff87ffcdeb244b90bbf823fc3d6e0bef0fcf938642d6a17930bff87ffcc93246b905e985f4cd3d22a892f5c831b414da09330697822fc147e0d39049185c0c155228dcaf5cc7ffc12920911326c828fc3d2208cea35cc79143ffe08b304228e66c10de0d2f04b1833a476897cb9850e85e4c2ffe0c4306cc87a6416662dc4a25cc59142ffe71e9045a82d64c17170b9854c971643f1d60b9840083074b6720ca5055285a942c2e083706b78317c12be7058ad9cc307417266e390b618370c12a60a57043b8214c557a0a93068185a6c3d36099b0b79827cc3be60af3044585f2c121616cf234c8241492316e39bb1c9d0e29c73264b06615d8e63fde5c3904a49270494720aef0f488313a9473333d05498308c3e660d390b4c8313ab87317ad054c97164189d7439840087bc4183a0b932eec8200c1806179706db8b8a4ff821e1b0b8d8577c2de61ff305da82bcc11160dab0585858fc2c122ca90b2882b44166a16d1058898862bbb30c1d0bc9967643f5a0bd304598e66c2c3a4218acecc307412920bed24e0824443cda17d31ece9a7a42c3a2a891ccd8a9742de61f2b06d599364a5b21f1704aa9f362a5b31fd50f998308c5aa57cd98f7885ffc1a6e160905c1859442e6964d98bff87ffc2e060cc3048d827cc4d461eab057582a4c13aa092305565bd6610020c010bc985ffc3ffe1e77058f877fc13fe0aff06ab87d7ce3d208b52c2c9b9a4d9220b5504e798fa4b8b2094905f692704a03209110548831cc2dda17d30431921a41682097139f485c0c3c420b1504618adcc1b020d8d048d8359414ea09f30f3a8f0a2b8b309f1050e85ffc18861fad0b249d2645b8a1e98ac2cc59142ffe485984ac832bae0b3179338cc8327cf7321fad06d682f4c2d3e08b3185e8340ce932164ebdccc7bc4129249c1048885f4c7b3a16092acc8340c3e660c2305498b2a4b33155998bff8330c2daa2d89048d5666613361df30485973a2e3330bb50bd687c7c129249c104ca87f542fa6383d13698308c5e254699840083004e9320949048882a4416821e211654836043da208c106608d132e93309f10b2489482c93316450bff87ffc2efe08ff0f5b82fbc3f3e6619060e85e4c2ffe1fff3c8c85a6c133616f30ef9827ac1a360cc30461994642c3a17031ccd828fc119e08b30f4882f4c14da0948b28cc7ffc64c20d2ebc8cc2a4c19260d232434524662c8a169b04cd85bcc3be6088b04158b2a417894e198b2285ffc3ffe661984ac834ba8c3308cf0bff87ffce43209b5051f5c8663d22086d04a4588662e420d80a10cc9e7c90d2331eae0cc7bc4172617ff39f48230c3c3616f3044585e6c12b61609353482d4aa0331e4505c985ffc110e0c2724e087c9417da17d30542879b4e7d25be984619d1a474921e1ab9f4c2e4c722617feb1f4c5bc42e76175b067d82a62dbd315fd19e4537a62c8a09791f4093242cbd3179306138299c56a20becb4f4c9d4c623d49e98499859b2e3d317930b9d822ec5f82175b056d831cc10ce2aacbb74c27c4110e0c87056d8576c1176162710be52ba613e208490f248d712c5d370d1114050ba62c122ca92e74c594415a16ce984f887914e1d20adb045d82bc411920cc90f928e69417d970e984f887914110e0c270f9285b2417d96f698f7885ffc195e37e10fc185824595208c30f2885c446bca171aa9b4c27c43c8a2cd130b482b6c117628030578823243e4a1f0706438236c2bb616c70b13859b417d961698f2285e4c110e0a6719ce5b9a6d9220bb5059f5d9a613e22ecf292082b6c2de20c4924e05a9a62c8a17852e345c9a62f260bd30433926a418cd7c699870884e2b8d30b6d05d95b1a618021ea105b85d1a62ffe08c305d98c0643c35786985ad85aec676a1688a434c7914143a17930fff8218c64fa3e7f2f94829742c0609030f6987e5c3efe47813554829bc89c215ff0416833cca55241a8aed4c27c415e2173b0bad85aec1a8e0cc70b44829d411da098ca4d4c5d6c11b61fc705e38d26283530acf275482b6c2bf637eca754c22ec174e16f10b4982ac418725aa9927e82662d5536ca90f2298aa4a5530d05056758aa67d020adb0afd8dfb4159d6ca985c985ffc3f9a08cd04e6820b43bbe17bf055f857fc45160a6305a987c0c537a172eaf94c7914bbe2082505129e424f65167298b789a72415e17b2984f8879142f261fff23c0920a42c5a1e2d0f4b8343c14fe6131067982dfc89c21faf30948798c137e0d7105788dcdc131961298b2283074172617ff04ce8c47c13d616c50b798a6a42c161e1b1f408330c11860adb0681832cc2bf60b530f8187d3c187e17a905da82e643dbe0911187087b4290530c010f22828743ffe4bc90f94832a42e1e0cf31e0085e3c18ce44e1046d833dc2c0e0878a5e4c27c4ac9249c91e008219c14ce1e670bad82b6c2bb6173b066d82eec2de259c999da99002d393414904f852726183a17ff0fff9752415fe44e1043790b24133a09eb0b798786c7d020cc3056d8340c15f615fb046785ea45e8d42c9860082874172617930fff858f43cc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f10f9d822ec197608db056d87b6c3f761f4706b38251c3ef64a35057f8277c82aa0a4d045f528d6e3d21fad1e4c548d63c8a17930bff8310c15e2173b0f9d822ec1976175b046d82b6c3db60d4706638371c3d4e1fbb0b4387d1c1ace088704a38309c3ef608470f9282a14faaa71e9045a96b54cbaa0bd335f287eb4196209490b4882244e3aa0874b2eac5e4c2ea60c7324e0826341b5a0a74b8eac30042f260bd335f287eb4196209490fe085f04f5aa0d8d1b41829d2f5ab1f950f8c56b5618020a1d0bc985ffc18860863043982f4c2fa61fad05f6879b42e1a088d3faa832c412921691044887f0410ea0a5521128bc72feab7e1521aa9bf14af8a40250b2285ffce6aa09590fc182e4cb7d217feb9aac58bc185e0a4d065750d562d622682beaac7ffc2efe08ff06cb87adc161e0bef0fcf82bfcf4aa09df0b2285ffc3ffe5cc506975055618020a1d0bc982f4cd7ca0c6d04a49c2942f822828bd2ac2a54fd2a72552de29af92e4ab17930ba0832c498aa0b8d063982bb2d8ab2ca9056853156100216450f2282874172617930bff87ffc1a2a0d5d05ae9a654116608450639834bc10de098d04ac825e414ea1e750b2685dac11d616f30ff982bcc1116179b15dc82e6c1b023d2105a98258c19d217130f118cd7ad32b179305e982bb4131a0a7506369c292fd2b16450bc985ffc3ffe0863043982f4c2fa6689506589f25412920a6d051f832d4cc325c18be4ac30042f823a710f0c82ee42c25549584338d8fc2eb609712c4ac5cec15e16895860082874da2a0af10b9d87cec2eb608db05ad8241c1a8e0cc706e387d1c16820b15057687a3414ea16b106369c2941aba0a1305225b4561802097106b882d043eb608db068382912b22b0c0104b38359c2eb608db05ad87cec68817e158fd69c054cc2a0af10f9d8f0f4b42966158600825c4151a6244ad0ac3004143a173b0f9d832ece3d2175b046d87b6c176a0b5b0b438211c16820b1521128357417ca0abd052a5c056143a16b10b7887cec197608db0f6d87d1c1ace1f7b385283574157a17bd0b8c5af96180217930fff9b31415e2173b0f9d822ec1976175b046d82b6c3db60b5b05ed820ec120e0a4706638371c10ce1fbb040385a1c2c8e1f4706b3858ec128e0c27042382d0417a617d33ab29fd943f5a51a505f682a54162a1e6d3462879d42d62164d04a485dac3ed609110b79877cc1b56179b3bb25fd963ffe08ff0fcf9999415fd77658b2282e4c2ffe71e9045a95894faca666504a98295c10ee0b592e425f5963cee0b1f06ab96164b9097565860e82e4c2ffe1fff0ffe8200c2efe71e928d2822d4152a0b1506a19a3141a361e750ef987dac2c996665840085914183a17ff0fff9e19412520d29057b82c3ca34a0a95058a9a3143cea0b590b26899742ed578658b2283074143a17ff0fff9f69417de1fad38f494694116a0a95058a90894176a68c506ae82bbc3cea163d05ac859342ed625310fb55f696143a1fff30529469413be0a4d045f85ac418da70a506ae87c5415da0b8ca8d2c3004143a17ff062187eb4e3d252a504a485ac4d18a1f150b50835741ba22f713de2821d2a54b09f1050e87e24894a68c50f8a835741b461f330fee834e2894b70a505d187fd43e6608350ef25c2965ee209a30ffa582963ffe0a95058a9a3143cea16b10636859341292176b0fb585bcc3be6179b068d82e4c16a60a450b2285ffc3ffe6525069782564a2496525850e8f9f4844a1fb506ae87d442fd20ba0a892c7ffc1a5e461913605f89619ca0d5caf12c3074172616c30f6185c4aac4b0801060e82e4c2ffe0aa50b52835bc18be095f181e824d2844b0a1d17b8829542bba09dd1c1e5d096884a2f710afe82952884b0a1d06ae82f942dfa0a54a412c5a7c149a1f1ea812c303c149a0bf6a012c77fc2d7e0a4d05ef5bf16163e1eef0526823baaf8b09ff0aef82934197d7bc586418d162b78b1793043998f12978b0c010b838c904110d63c58600879142f266cc5057885cec1176175b056d82d6c1a8e0cc704438309c16821f25063982634171a0a75058a95b141b5a0becab62c59142ffe1fff0bbf823fc1b2e1eb7058782fbc3f3e0d2f04ef9731612b22ac4b662c300412e20b4105ad85d6c2e7636ccbc62c22fc149a09deb462c300416b60d47066382d0414ea097106c657d163c4e0d27059385d6c15b615db0b9d826ec13b64f40b5a2d1514928a61453ea28ab14b2894345916785ceafa8b0c970fc682a5ada8b0c1d1b7c85ffaea8b0c0105a08fb7cad0945458b5f87e343f7d59458f1787e342c5d49458f7787e3413dd51459cd88330ac28b0bbf0fc6832fafc8b0adb1820579163e3e169f0fc68267aec8b080118a2836042d521618bd22c78dc2e6e1f8d045b52916950a7904b922db92415e1524584b69d1a2c48b0b4105f68d04416b55c4585ad8276c2eb615db06bd8269cd50944458b79829aaf08b0afd242287b6cff094845860085b6c3ef60b4105f485c62ff0b0cbb1b6657e16183a0c9d119a8577aef0b09f10f2285e4c2ea67669043987ecc3e4a0887064382b6c2bb608bb0b1385bc418920becbac2c27c43c8a76e90f929c7a42de20c4919a89c61615b651858bbd8349c890941858f929fa162e0e08870bad82b6c3c4e6484ab42c2d6c13b6175b0aed835ecd50b0b27338252a1615627084b942db1a42e315285865d82aec3db615db3b82572163de2090b054590ba2e90b0b933c4285ffac90b177b2242c2e9cce0978858af98974c56e568858f6d87dec2e3170858b78942162e760cbb055d85d6c3db615db0f139dc163ef61fa73382c28747b822d3704c985c642f7a0d5cb982c5bcc3be609eb0bcd8346c7ac15d058bc99941419460bd3043994d02ca0b1e39100c82b62f20b16450f2287ffc156216f10b9d87cec11760cbb0bad8236c15b61edb05ad82f6c10760cfb05fd8351c198e0dc70f138219c2fb61fbb04fd8201c2d0e1f47045385a9c1ace088704a38309c3ef61f250542931e4158a1f4523fc95fe41532) (ReplayFast.packedGroup 6 0x65e92cce822cc19da0d2d0f10831c4a13a1ec9051785e44db3b1f8317f2536763c8a57ed0b0285f149fda519d16de5667618021e4505a0826c4a539519d8b22879142ffe0d732b4e9ba76ed3a170532f45da7656fe1792ab4ec5e4c1b62741d05e9997a411660ced06969b272a53b0ae50bfa8341410720b910b105b2762ffe731d284e828bc803a1f830f28829c45fca1ec90f1085d42a13b0a1d0bff908743e060cc30f0d8246c2de609f30f2d858cc18462b5d0bfa858f4fc49731d8f78859141726441d2c8e82d4c2f360a5b0b7987fcc3f961e8b13d082f12b23b1ef10b2285ffc3e060cc30f0d8246c163616f304f982fcc11161eab0f2d830ac2c12163305e28308c131217f50bd282752843b0b930bff82d4c2f362f1719115d0762f260d330b9982fd2883b16450bff828bc3f0637e104618b2a45e920b1aa00ec5914175e168505175bfb6908a0d5ca7f6c7914efdb0d05062755fb613e216450f2285e4c2ffe53690f929b3a42fa61f850b648f2d412660ad924f687bbc163e09ef057782abc1ae6084d3f76527b6bdda1e38b8f6c3004f97209990be082642fddb333d193257bb62c8a0a1d0bff931c4139e6c8d06b99a7a416ba0d5d18a08a902e5db08010f78827c42c8a0b930bff878243d1242cd0f39825cc1ae6174504e2837147a326dcd2116879dc163e1dff04ff82e3c1aae1f5f05a985e6c3f36085b062d8296c2de609f30ef982fcc3fe6160b0bb58232c2be6174b0f4585824935a1fdf3736831fcfcda0b490fd885b4449a60ad0bf36c59441ada6c2cb736c300413e21e450fff82034be8a549534ba82534ec5a1f253fd685bc415e20cb1062485ac4a8c209712c8a82d044d9a0b5b05da85d6c150e17870fe39d094191a0becbfd6c20041802173b0f9d9c7a42eb608db05da9b9a416b60cfb0fdd827ec114e1651056885b4412220b11044c836043c420b2105a087e64196270b904a4526b618021e45054a8e3ac955a4ae93b74885e43e4a71e90b7882bc4196216b105a0825c48a994aad8f2287ffc945a080d2fa295254d2ea1e4d0f3a9d8b43e4a0ab10b7885cec3e7608bb065d85d6c11b60adb0f6d82d6c17f60a470fdd8201c2d0e16470fa385a9c1ace163b04a387dec143a592d2e9685774e4415d2d8600828743f460d5d251a9211416820abd28d2564b618021e450bc9878e41a720ad90634826e4108a0b4128d282f4aec5b09f10424879241492482cbd16c287413ba1fdd0f8c528b68a9a16b106d698d342de1422dbbe682ac4a50a16f0b616c7bc417260b530fcd8296c13e61ff306c587a2c4425482d8b7887cec117608db056d87eec184e37cd04a453f3661c22f98bbe6c27c43c8a17930f138249cbe8a175b046d85cec2e0e1fc705e39cc042de15dcda5749d612db9b1fff057f8791415620b050b7885cec3e7608bb055d85d6c11b60adb0aed82fec3c4e086704038221c3f4e5d050f9251b3619460bd2bd66c3074ec8a30df18a2823a42c321ea904ce50b363c8a0b053ba657336a99a0b8eb666c5ffc2ed632a30fb55533610020c1d0494834a42eae6c78b466c583c2dbe09ef0fdf822dcff8140cd8ff78b964179e08ef0f288d7a2ee9b4a4525429c034a91a414d22a685ac41b5a16f11ae298d362e761f3b0bad8236c1a8e1fbb0b4387d1c2cea2682a2a6d253418fe16df052685cfa929b614d0fef87e343d7d614d86268a492829b7b8d04f887914f49a0c490b78822ec15b6088723c65e93613e21e45050e85e4c2ffe0c432bc682ed4db1a1f250b8387c1c110e0c870bad8236c15b615db067d8371c13f608a7045d8589c2de20bed0fc485bb42ea6658cabc6c7914edd2478db6c687c92f71b16b106d685bc42e7608bb0bad82b6c1b8e0c27208892702db1b798d1b66536362caa0c550eee82f92cb1b0a9911e29b232f31b09f10b9d87cec117671e90bad8236c15b60bb5067d8371c13f608a70613904449382164906d682a64f9726c8cb946c27fc177e084d065f50a363cee17370426822dad91b0b4f04e7821342e9d548d8f2287ffc11fe0d970f5b82c3c17de1f9f057f836fc189a084d04ef822fc2d6216f10b9d87cec1176175b046d82b6c19f60d470433827ec3e8e08a70443859d43e4a0a853406828fc5a3216450bff87ffccc321e450bc993834108a0bd3063682e8c17e94e0d8f78827c42c8a1fff0437825e41ac60d2f054c8df842c120871360685924f97208ceb606c2fd4184617130b6c85a6c2de616cb06e589d72d01b17650436877d2e01b0c010b22879143ffe080d2fa295254a46a097106b897ed4d2ea1f25317a85dfc11fe0d970f5b82c3c17de1f9f057f821bc12f279f505a09c1d46cbe78c4bcfac28743ffe0cb10b7887cec197608db0f6d8776c108e4e193dba822d45a323dc9051f8277c11ca16911a92879547e2a1620b17ac5e4c9eea0cb10b7887cec117608db056d87eec184e40f5287a87eb417a608732dda543d617da0a8d2dda503d62f265cb5251a821cc17a54f758bc996f14d7ca0bd30fd699852f6eb17930fff832c42de2173b0bad8241c1a5e0a450459821ccb96a0a953cba859343cea4174bcbac5dace60a1f6ab4bac221c978a0adb0658822ec2de141758fff9c1d42e820cb10b7885cec2eb6090706a38331c16ce0a750697828742f2627490522822cc10e60c730b46834541aba0b5d13519cad4477e162304b185c4ae0eb17932de29645417a6689535f257ed63c8e09470bad82b6c16b616bb045d99a042de15bb593669e6d42f260bd335f287eb4196216f10b9d87cec2eb608db05fd87eec15b23f4cbcdac5e4c2ea65bc5065885bc42e7608bb065d85d6c15b61edb0b3d8351c198e49c10fbd8e2641a2a1f950ff485c62e56b0b930bff82d4c7312209cbe5acad243f9d5cb584f8859142f2617ff2a9a85d4cb78a0cb10b7885cec3e7608bb0bad8236c15b60cfb04fd8229c153256c538f492704116a164906d685eb4f9726fc52be290094e6aa095913b894094904a2fa504a7554d62f261fff05e99af941962))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44e30f578fa0415b609bb044385a243f0a1f2506828593a89c708010f789ff041062163106db857c4f686279ea071c27c43c8a0aaf1f4082b6c137608870b4487e14efda1f24adb1c30741726169d0b6187b0c12a60a57043b82f7c16264d6384cd8366c3be60bf304858346c165669638b2285ffc16b231d5142f8230a82c70c1d05c99730c88c6169d0f4e85b0c3d860953052b82f7c2d7e4025058985a6c1b3616f305f982bcc165616450bff82d64f8d231d4a231c2004183a4f2327d1824a41a520b29067382bdc3e1e1e0128128a8729f4716450bff82d648f4567a385318fa228f470801060e82e4c2ffe4ca32b5191534bd460ca505528317c3e3e169f04cf826545faa1e2b05958330c2de60bf30bcd8366c15260c930fe98e872bd4768cd2fc293a8e423e331ebb51c7c0cd3d156a38600827c48d476ca30bad85cec2de20af10b38825c42d1209bb056d8336c65016ca3a051827c2994709f10ff3835bc3fde08ef37e287bbcde466b83057885cec2eb640a38b5d831ecab861688b791cfb94d1994f2384f8859143c8a0ac504bc99f74a2461fe706b79bf14155e3e81056d826ec14f608870f6385a24ab861f85346687c942e0a65e93b4e82d5481995123840083074ac460ca5055287c7c2d3e0a4d1cf25588e180209f10f2285e4c2ffe5ac3056d826ec14f608870f638299c4c62168906a49570c8a9a4c911f5d829c43f0a0b17057887c942e761f3b0b8285d6c11b60bd332f482d6c140e1ddb06769da743d9217d506ea85e44db86248905a087884db3a0c2eb6e1c30044dd21eb111005570e18020a1d0b38823b415e25da90b9d85d6c130e0d47066387a9c14ea1e8d05de99b0c2d420894b361c79143d922c1125ae56b0e18020cdb045d85bc415e24de922a6825c465015cc3840087bc42c8a16810f40820c42c6208090604836dc10ee16010580857c42fe21e370b9b82934b6860ac50fa2825e448ae7b4391938575ab68716450bff8dd1ce68709590f6b54d0e10021ef10b2285ffc152a51030b4087a0418620a310604836dc10ee1e7706b99b40c7a327d830b2285ffc11a20b5913519690ca9fa0bb53e219c90c2bad5a43845b90a34423e0c92b921c27c4be8a549506b89510af88709f131c197d14a92a6b832a21c2bc42e761f3b045d832ec2eb608db056d87b6c107616bb05fd8351c198e1ea7040385b1c110e0c27042392b742d116b838600827c42ce209711ee658e0e116e428d19325f60e2c8a17ff0f3a9a7f49bfa0bb505ac834dcd99a7183056d822ecb505718384f8830ec137608870f638309c14ce1689272e85814e10615d7354187b5ab5070db10b785aa0e2c8a0c1d0bff87ffc3f061e510b428230c3c3616f30fa58372c7c7e08b90f9e8358c2cc6164d1ccd5c20e2f260a71057885cec3e760cbb0bad8236c3db60bfb06a38331c3c4e1ea7040387d1c108e4add0b3a836c4e83a7add05e95b40e13e216450f2288c7c12f20adb0aeb826ec110e16890fc28ac9aa20709f10b22879142ffe777d0eff835cc7a3249fd34fe82d649bfa0bb5317e825e42cde0db111408fa042de20adb0b9d87cec19761fdb061d826ec110e1ec706138299c2eb608db0f6d85a2416b60bfb05038351c198e1e270f538776c100e1f470423829c49cba1f85256e859d4b33a15e913f4878629bfb2631056d8336c11761f870b789b5f415e169fd8fda8e34a93fb41fd0b2285ffc16b262fca0fec27c42c8a1e4504bc859bc7d020adb04dd8221c3d8e26310b4482ed43f0a6e9d0f9258bf62ffe5e2504cd877cc1a3608c30fc187cbaa9fb0c0113188d57415b60b3b045d82e1c3f0e16f10578903f694fa35aebfbec200461be31450fb48dde2eefb547d131882b6c19b60b3b045d87a1c170e1f870b7882bc4dafa517cbebec5ffc136a0b3eb6bec300413e209b1140182d042d1209a10b5d831542eb616f5121e545f6180209f1333e929f416820c710b44892c43fb22b1cb33ed29f48cfb0c01050e82d0413424d8ca53ec300417020c211a9283154192a167106b899a045aba29c4aa3ec300413e208b505da87ed4b27a16f1057899ef42ce209710b44826ecdf7b0adb066d92684168157bdbc34827c2cf7b16450bff8c5c4f4ba67dd325e8bc94189e09cf06b98333ceb795dbd84f883324646e2802badec27c4e57a16890b5d87aec1376175b046d82b6c158e1fc705e3836c4169e6c8d3b4e82fb42dda08b31f409c5742ffe399b178a8a28ae57b0db10f228ced42e0a0b5b066d85d6c15b60ac73b4e997a2c97b0c0104f887914ee7a1f250b838221c2eb60adb05ad85aec2d120c71339082d02ee7b09f1046485a242d761ebb04dd85d6c11b60adb056387f1c1a0e0bc73a9e82fb41b62553cba9edf4042f25553d8bc9859b42ea63e810522564f613e217930b9d87cec11760cbb0bad8236c15b61edb05ad820ec2d760c7b067d82fec1a8e0cc70f1387a9c10ce1ddb0bed827ec100e1f470b638229c110e0c270fbd8211c2d120d49256e859d462e27bdd29b49b3a416660a9938f699f7413ce735cb3eec59148bba17febdeec59143c8a17ff0b0285f149bba769d32f48221413ce79dd39ae537762c8a17ff3d2e927748bbb0ce73ceec2bdc171e0d732e66527763de216450bff9cd741412179706ab87c5c1ae60db104f39d0747f3a7addb2f4822cc1a5a509ca56ec5e4c2ce208ed05f697d74135a0bd316af828742ea25a21058a8204c18261e8d06ae82b6419ea0af5047a8295417ba0938afaec79142f260a752ed49da742cda1e8d0f9285d4c1a2a4b5d8fc28584ae6bb167518b89f9743c8a1793054c9e97482ba53690f929b3a43f0a0b3338f68333c9b3a715d8b228273c12f2084ea0aedba743c897e5dbd2e939749fda565ca72ed4da4135a6ce8ab2ec79142c0a17c5392e5e9762c8a17ff0faf835ccf969725d8f7883074172617ff282e87ff41006163f059785d0c6fc21e510b8d8582459521ff30b8889792a0bb164526ce87b14df3a6f69059f5be762f2617ff06d89d07417a6) (ReplayFast.packedGroup 6 0xa2b0535833ac1ad61deb10eb8267418460815171085a2414e216710aeb8f4dc116d7dcb8b22879142ffe0d732bb989e7aab970c1d0bcd8216c2de61df30f15877ac7a660994a8e5c79143c6e1dfd2bb99f32abd970c1d0b0e82d7410323d1938f99982cae1650cb0f1b90b2ce59772ed3a19877f4f99542cbabb987912f99772ed284282bc4180257bd1d5c85d6cea8a0d7b0f5085c62d19717ff0fc1879442cb150cb8b22830742f2617ff0fff82a5494961f45272585e9414ca08dd056e821942e6e0cc3069b8786c12361ead0b79827cc2f360aeb0f2d832b42c6639c106d8822cc2de2173b0f9d85d6c11b608670fa38da0c17a54e4b8b2287914a0961e7704bc8575caee62326b525c29143e494a4b860e9e22ca0961e771ccd8e94c753a26a305498324c3dae1f5d1a888786c2de61f8b0fa58794447e1504b8bff98e2c16aa170306618346c11a21df30695826542ffe0c430ff2821d4116e09472fda88e4ac7170d3730c585cdc8b16091b04f9859ac41120b230bba5162e183a0b930bff8870411860cc305c19b6cac3170a1d0f5698a2c15b60cdb045d8349c174e2d51140193e4c1aba3dc104518264c13c67268b145c309c17da1e6d26458bbc43dad4c8b8f0d85bcc3e560dab04aa997caf11717a505328219455121737069b879dc3d5a1ea306d885bc43fea24110f9d55c2e13e217a13dd98346c3be60d2b0ef08e5b43c6e0b5b066d85e54172a175b056d85e9414ca08650b9d85d1c3f8e09bb0b9b834dc3d5a0bed0ff2822dc11da16890b589d82e3bea1f0d04785982e2c8a17ff0f39835cc2e8a1ec506e28d0643cee179b0fcd8316c2de609f305f98202c1416160b0f15829ac17960bab0f7582aacdfe617a10ef08bd043c6d6ff398b782a548be60995046894fcc15b62d51061185dd43d461736a9f9c5ffc1886094736f9977ce16aa0874b6f9c7ffc12aa1fe50bb6997ce45821ed6a2f9c29942e6e32b728398218c556d71f38b22828742ffe6a7339b982b6c1176177b069382e9ce2e60d5d0f1b993cc1ae617450f628d0643cee1f9b1ee08264c13e608630bf182f2c556d64f3a7b99a3ccdf66231f0f3b5a3ce2ffe7b730535859ac2de609f304f585e6c12363f02a7b9c7914cee657738bac82b5acee767051ba3879daf6e7231f0f3b946ccaa661736b9b9c5ffc13760c2705339facc66a21fed0b9b834b4d0e60d370b81825941aea0a6b1a8c859aae2e70c01050e8336c2ef61f870693835746a4a16fd0b2a85c543f7a0b41051082c62d4e717a12939877843c6d52739cb68336c62920adb04dd8299cfd6633510b9b9a1cc14ca0d37259989e22d0e709f13d9985e4ae0e71de13559541ce143a0db1195b85bc42fc64344b7d9c299410ca1737069b87ab43d463c50bdd9c5ffc11860cc310e085c0c1a6e0bb50f1b8952cbb670b831ce05b6ce3eba0b530bba911142f3565b38b44831c4168179b38b8a82d02b36744b30b7882bc42d626d7ca8d9c5bc42d623d02a0d9d78cc1b257eb384f885e4c13760c2705338cd443fda09ad06d69accab56744b33559c27c44c8a3d85345985bc415e20adb04dd8309c66a21fed0624833242d1144b3860087d842dc20b40b459c349c174e5932b859c3574a16709f10bc98789c1a4e175b056d87f1c13760a6719a887fb4f66717ad05d69acce56a21688a599c59143c8a17ff06b98d0643cee179b04fc85bcc14d6553386ba85dd41a5a0c231368564ce143a5e33149f9c4ce1b2616550f2a82ef4107a0d5caf19cbae414396e33860e8324c15261e631cb4598ce143a17930bf18778cd4670d5d0f9182f4ae4670c01050e877a42bd2746106ae570ce143a0c6905349bfb2e86753431e8c990ce180209f12ee9879dc163e1dff05c787d7cffa642d323515ff4e2c8a17ff2be99153490b26c90abe9c27c4b7a64b53175a827c2b7a71e4539e992d4c13e173d3940182b6c110e1f2517928273abba716450bff835cc82c642d334e982bdc11de62d304f75a74e10021645060e92b4c12520d2905948339c2eae1f0f0b478780417ee160f06268a874158a304ca569d6d4cef2572d38f8f83134133d62d386269de4a85a70c0104f885e4cbe8a54951b2f93e4c2e7608bb0bad82b6c2d760c7b066382d9c128e0c27131885a242ce208ed1e5a82fb43d9209ad232982f4ab6a709f139a992d4ec0a61688b9a9c30043c8a1793140182b6c14f6094706138299c2ece26312c29939742f8a74532fa28d97c2ce208ed27c987b2417da173b04d685d6c17a60cc72329d494c7b860b5104e882d0413625c52a929c287410260a7304de82e32b8a70a1d06ae85794782574538f2283414bf25645386618230c3e0673e8ac29c7ab4abc5685385ef831343f7d70538aef83134177d60538b5d9014e2eb6173b2d4157e4e2e9e0c4d04a753e4e49820c00bbc9d6d8cf3c66992b3c9c2004183a0b930bff83294154a0d6f062f87c7c132a26d30f15834ac165616f30ef982fcc2f360d1b06cd8c0b2d3270801060e82e4c2ffe7be3324983294154a0d6f062f826543c560d2b059585bcc3be60bf30bcd8346c1b360a9306499324c4da62fcd06615324e2c8a17ff2a49c25643f9d64938b2285ffccc261fe70ff79424ce127095905e75424e3c8a0c4f368982d543d5a6fe30600827c42d1216bb04dd85d6c15b6173b066d85bc415e209b105a0825c4819a09eeb689c300413e20aef2b0985a242d7609bb0bad82b6c2e760cdb0b7882bc413620b411820825c4155e7eed04f75584e9fda4e5cb309c27c43c8a179306d885bc42e7608bb0bad82b6c2d7608670b449578c3d5a09ad272e82f4c1a0a08b30667859142ffe601304ac87e3ac0270c1d3fe08e66c2c3a279eb7f1ca00cd9d20adb0442997a2cfc70c6f193282efaf7c709f10f22836c42de2173b045d85d6c15b616bb0b449578c3d5a6ae3272e5578e3c8a65e90b829b3a2f3c709f10b2287914158a1f4504bc9038c95c61f1f0f1b937a41b5e0adb04dd8221c2d121f850f929ab8e1a0a094ea571c27c43c8a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eef04d382c9c3f4a3dc10bca8364c3c5616f304f5826742c7a26b8b87dc27c42c8a1e450bc982c7c12f20aaf068285ea4b2f6396d05ad8336c2eb60adb0f7d87fec2e0e09bb057d8299c3e4a1f85042282a642d120bd304cc82ac477d1597bbbcd82734119a1eef04f788b94a3d60bcebf3dc30742ffe1e2b069582cac2de61df305f9827ac1a360d9b04ce8c8241185527b843289e22c4f7779b1f409f1ee42323c00ae3dc20043de2763b0fe8820c418620a310b188239c3eae0bd7061b82adc176e0c770b0082c042be217f10b22879142ffe0a290b7c8234416b256bb0bd08e5b416b60cdb0bad82b6c3c8e0a671e00986ec1ae634190f3b85e6ce7b616f30b9b878ac807561bb8bff8310cdeb617950fd285cdc139a7e3aab5dc5914183a17ff359582734105a08cd0b9b879dc116e1fa506b997cec132a0a15225d82674782e5680a25dc5ffc2e06514519145a2ee3e7608db0403942ee2dae54e10f22502ee3d8e553abf9dc5ea43e315f3b8b229bd6c158a77dabb9dc2af410f1573b8b819da8ace7709590be751cee2ffe0c433d1682a0ad67709cd220d52cee78024053043354cee13e21e450bc982014180a1f24b69dc5ea41a0a5aa8ba9dc2b6c2bf5553b8600827c415e216f1167f9ebaad27752eb2e229a1acffb5513b866d88464e7b5413b84a39f8ee10ea7eb2af1dc3194133a1e1506c05d8ee100216450bff82d64c9b630e12e1d9bd6cdbb6179505ca83194f87708a106c0570ee2c8a0dc51a0c85e6c14b616f30ff98582c3c561e8b0f6882e542e220b111ac8500ee3f4a1794bfeddfa1415b61ec7061395f6aefb77d5b060e55f6e180209f11cb690b6ce5da0af1167f996cae7b70b5b04ed85d6c2bb609a705939fd6adbb717ff276d8b2a411160a8b0b79877cc3c561e1b0ef5938e2e3b716450bff835ccafd67deb188f57b6e134e0b2727cd53b6ee23616d0bb6dd7114975556db840085e54172a1ec11bf456b6e2ffe748505818a82ae5b708010bca888cc172942db841694212f9b70801060e85e54172a086506329396ac9b717ff150587c0c172617ff0af99b51456e61df30f418ea6afeb71ecd1ee099baadeb70c1d05c985ffc3c560d2b136985bcc3be609eb0bcd8346ca6b70cc30b8187c0c7dc57d5b8f15834ac165616f30ef982fcc13d6179b068d8366c19266e5b060e82e4c2ffe093d06318ae6c1a856e5ba195826729cb70c15232d5d96e2e6a0b6d05a95996ee5da7432a32dc20546a817a5b8b9682b52b4b72cff05a05a96ecbd21688a52dc20043de216450bff87ffc11020c81054082f842fc21fe1050487d9c15ce08170f0b87a5c1b2e1f970b2b828041a021df12eb595e6a9f373dc13b755de6ee5da5dd2abcdc591410324a1b318d90e6c1b8a34190bcd85bcc2c160ad0a1cdda26ce336178d3acd87f34162d759b854a8ae74105a3ebb1e008299c15b62f0d04f35c66e81360a9515ce859143c8a789b1e00833cc10ce0a670f33952541aae175b056d8576c152e0c4d0b9d82eec2de267293ed585f9c192e0979111a8bf547ea9789bb9769c26cc865689b8f229226e2eb209e6b84dd7114d0d6508525d55026eba360d6104058302c2de61df304f585e6c1a3622e10ef356c6e143a71730afe828f43ca9531ba68d85ffac63717ff0bd09186cda355d1b8bff9b46e66224d1b8b0582c2c2de61ff304f585e6c2e363f02b48dc7c0c9b560b52b88dc5ffc2c16090b0585899642de61df30ff9827ac1a56171b13255186e6832179b0b798582c66214a1b8bff8272415a2160b058585bcc3fe609eb0bcd85c6c4105541bb22985ffac837781b0f225106efb5616f0bc0dc27e4d565581bb97694d0ad03716f30bcd8d062e037160b048582c2c2de61df30ff9827ac2c96171b102255fae183a17ff39f58330c67120d1b0b6e890a2e7d70c1d046e83374464a1794bef5c3074ebd60d3d059e88742ebd70c1d0bff8230c4da60d1b05ca877cc117a31b0b8f5da1cc3fd951eb860e85ffc64c2099d0461828547a614eeba4b585a22edd709932d758364acdd7099321758364af5d716b132d956bae143a17930af182f8cd46552eb866d8e5b4a30942eb850e85e4c154608a32675c357413c60bd2aa75cd1e472da5185056d977344c6168eb9a3c88174e30a3840a875c269c2f4e175b0f6d8789ce6d56f6b84ac830ba9ed709f30f795ddae3c8a17933f4287c94190a0bd304339c1ac14cd736b8fbd8f704dad621fd3eb5dc8cc2e315d6b84ac8779adad71e450bc98269c2eb60907043382f4c190a6a4ab4b5cda142ffd496b9d5685e4ae2d709590fbb545ae134e1fa70bad8576c16b616bb055d93d02ecd754951e00559ae13b630e906ae519ae19460d92bd35c7b6c3ef55a6b866485bb2d4d717ff044591aac2de617031636509ae2f2609bb05dd82b6c2bb62d510f3391b32c8d717ff05c194912f0d71e452c35c5d64139d686b8b5d826ece0d7175b056d9ceaac0d715d70f578b1c41b5d5fab9e008219c14ce1e670bad82b6c2bb6173b066d82eec975743ab0b785ceae1af609a7069399c12875759c904f85f6ae13e228030b5885a229b5717ff05858e3e43fe61e830b8d8230ab3570801186f8c5145a2a09e8a8d5dfacc15b608bb05d3946cabd570801060e824a41a52349cab55d42148e560af0a355c30742ffe088b054585bcc3be61e1b0ef58a20a855729810f925f2ae15b65cab866d8e5b2d95709f104d682fb411da16890b589d8b4e14958ab845d87e1cb36548ab84f885e4c13760c27053385a2452d20becb795c27c466523351047687eb42d11472b84f8829c47d623776b595c59142ffe7343229554cae7802381d053350cae183a0b930bff8324c15261f5d15ae832cc1a85452b8f229b8ac2ce60cf31e00879dc14ce5495056d822dc463e4ea2b715d7b2cac567dcb0f3b558aea3966a2b2ae58d0648596279eb515c7914f8561fa50b9b95dcc845750852d415f0ae13e21645060e85ffc8596279f39769421412e63419057885e6c3f36085b0b79827cc3be6) (ReplayFast.packedGroup 6 0x97b0bbd8349c174e2ecf0578835741b260c3d058c87a849daf17b90ff45db5e3c8a17ff0fff9535c3c5216f705878223c3d1e1ff705c782df417ee0bb50fe6877842df26d56aa6bc79143ffe4d5727ab898f46db2178f0aff85c7c15fe0bff059f87f7c2df27d56a7abc79142ffe1fff0efb85dbc3f3e0a5f06af8327c3ebe0b7d0b7c87c7cfaaf0bb50ef09b55efcae7c56a6abc7ffccaae49570fcf5955e3ffe263d1b6c82bfcd2af1fcd0fef5255e2ffe1f5f05be9759ac2af175905bb5055e124a7e5785928f00410ce0a673b2bc5d6c15b61787218b5195e2eb20a4ebd2bc7e1cd1655a578f5685d94103a1e5515f48309ac4af1f6d047693baaf8af0bb5342b5715e3c8a1fff0b7b82c3c111e1e8f0ffb82ed419e66857a8599d25ca72e0adb0fc39c65a80af179306c98264c114636e8a7cbc2a942d4a4e96abcbc7b942be967978f5685d942be97b978f2285e4c3ee60b7305e95ce5ecd2e5397866d8c52415b609bb05339a1cc66a14d97a2cb87912eb2f79970f225565e2eca372510a75165e3ef26728bccbc33e497555997850e99a5cdbd271978600828743caa16550fb282394dd2f79b306ae53a5e8ace5167165455a5e912e0c9eb34bdb59c1801469784458f6742de6369cb54bd12cc176a0cdb056d9d25ac52f1ef105c4836241ae95c9784f8826ecd4b54c9785f189ae2e92f09bb06138299ce3d63350bc4bd299c3ca2271d06d55225ea12e6b16b84bc36ac94cd50978f229825e2eb2164ea04bc5ffc3ebe0b7d378bd606cef354f178bc98309c14ce3b34b38bc2b6c8e2f1f87218b5ec5e2ffe2fd506615ac5e11a27d16a58bc591417260bc511648aec2862f5b1b158e5f45e2ffe0c4322b385e84fdce48170faf9385cb88a7e8534359461415b609470f638309c10ea57db043e953aa9c2f0a95230b8d064c2ce1f9aa30bc5ffc3f9e1e510fc19299c1b560bab043585bcc13e61ff3060d8786c1a960acb04618226418b20c19047e5a05e13c60d5ca40bc59142ffe0d73040c9a59c2de6160b0f0d91f9ca2ce1ef12df3858228fcf171138b382b42b7cf1fcf0b2282e4c2ffe1f832533836143e860bab0bd587eac10d61f0304f9877cc17e61ff30fcd8312c1ab60acb05a989124b8d17ee78bff85e3495ce1f1f041682334139a1f5f04cf85a7c16fa3c7ca573c7bc4152a17cd0ba68b8f43ebe099f37b399d9c2f361f9b052d85bcc13e61ff30b5582eac3d165f670b04859441ada0d34afb3c5c44f4b56f6785968588cc6ce3e6904ba59d9e17260b530531825b4ac4a160d0bd5877cc16d563678bff87c0c165a0cd4aeb3c7f343e3d6d67847087b841681756786cc8340c3e856567a89d8e5b28acf49670b0585bccd2cf0dab3f335259e2da271678f2887f3aa2cf0c8b30b3c27cc17567e67a53387f3abccf57270f785b99e92d62630a733c28a4eccf2b792d595599e3f8e0c270bad82b6c2d766a67845d9acea94cf17ff0f2887e0c16696267840087bc42da21ed1058885c44508974678f788d0847c221ed0a233c586410020c1d0f689fdf4f59a59ab0b608587417517fa78fff82bdc1ade724705f75de9e10021645060e85ffcab4e0ca50552835bc2f2a1e2b0b7985e6c6832549305c985ffcde8e2028aad3c2004183a1fff27a3878a412520d29059485b9c2eae08d7057b85bdc2bee090f05878223c3d1e1e010f8e8f1b42c8a1e450bff9209c16b2327d2293833ccbe4d6ca786008287419b6177b0693887f47b8209190af4877a416820d5d04e0837042d462150af93c79142ffe0c4305149421aae4f179b052d85bcc3fe6160b0f4587b442da253278b8888c62c64f16bb04dd82eec2eb60adb0aed8269c1a4e1e673fad5149e2c8a1e450bff82e3c1ae60a2927138f00414ce0adb066d907ec1aed4e2784f8859143c8a2a1d1826825e41aee08f706828e5b416b60cdb0bad82b6c3df6170704dd82bec3e4a1f850bbb82a642d121e891a965209e3c8a16290b7c859142ffe49c70b39879cc1ae617450f628d064171e179b0fcd85bcc13e61e2b05e582a6c2f2a0b950fd28303c3d9a513b102e87f942c1e0ce3149b87ce411ed49c7a0e382e3c13c23c1d18265071e2c8a1e450bff833ccc98e341d0bbb8a7c42ffe5eab0f818ce243f4a0c0f0f66944eca30a686b3f429421415b61ec70613954eac98f0b930bff88174a2760c0f0fd285e543c5616f30bcd8f07467126f4797bb89b4a9e8f16450bff87ffce48e1eb705f79751c10ca17950f1585bcc2f363419330c949eaba8f45470b2285ffc3ce6097304e29051a8a8f16450bff87ffcf9b6661937ad5c51e1a062feca8a3c5cec17766b3aa0a3c2004183a0b9305a99936c2f36085b0b79877cc3c561deb0bca978ec172972478f78859143c8a0b930bff82064b8f615f90efc82fe42ff20c170eeb85f5c3dee0b6f0ef78207c3c3e0bf105298234416b257873bc3c5d64189d57878f2285ffc830e17030432828a42df25d870bd08c384850e366905795761e10021645293d85e541b8a1e2b069585bcc3be60af304859c61e3da216d105888e0e2830f1e45060e85ffc145216f92a4385e8461c20af30bf985bcc3fe61e1b05f582674514642878b2285ffc2ce60d73058f820b4d27554878b2285ffc188645fb2583859cc1ae60b1f2843c20b4a5d60adb04dd8221c128e1ec7061395f6c13b615db05938f70410ea3478a583c30742ffe57fb2e03820b4a5d60adb04dd8221c3d8e0c27053395f6c16b609db289d85d6c2bb61eef04d382c9c3f4a3dc10bca8264c1b261e2b06958218ccc6616f30ef982abc1b9609eb068d87ce4780a099cae03c3074163e7e7b0bca82e543f4a0c65199e8324c1526173d04ce827ac2de6170b0bc587b2c3e3608b106d48a222aff71e4506798f004163e086705338799cfcf6175b056d8576c2f2a173b066d82eec3f4a396d359d87bba8bf716450f628313cfdf63c01053382b6c19b641fb9cb68bc32fdf70c1d050e9c3ec105a52eb056d826ec110e1ec7061395f6c16b609db289d85d6c2bb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1736b677c2d54cedd4cef8bff82ad473e67b6eb277d43bc2ffd44ef8f22877f43df20992b477c36842ca948ef8f1383572e1df7f6f0f22543be196a541ab077d78cce32d40efafb78b0f2fedf1ef920c257dbe2c8e6f6f99b0820729edf1f8726175ddbea1663dc1347559dbe2ffe1eb53bd35edbe2ffe0ab5060a82e5296df17ff21b782ad48b9d636fba9d87a6286df17ff055a89a8abadf17ff05aa87ad494b67246aab7c5ffc1b6a09b5066f5e5be3c8a0cf92c0d8f00410ce1e670bad8576c2e760bbb3acb5b9be3d620ab12bde85d6c150e1787233e5e9be94de7b2f0ef09153294df626f21379033c196d626fa06785a5a84df1e453037899948b9e454d04268783c1b3e17bf04df821fc2bde0a29275785d642e9d606fbfd79033c1b3d7fafb7d79033c3c1d6faf8f2292ebc1a4a6baf3dd7821343c5d7bafa2e795abcc99d6bafa2a69c2ba975f1e4505149d6baa75f09f10bc9826ec184e29210516858b42bd975afb2d79033c2bdd65afbcd79033c10fd79afbf5782adc137e084d3d8b8fb94ce5e60cf0f6f5fabe815e48af3e5793abe3c8a16f939a755abe183a0b930bff85a6c133616f30ef9827ac2f360d1b29ad8230af95f17ff22a69173c13361df3068d8330cce5e0d37041f8c39419bd48afb96791cbae15f0c2f0f6b8fb943c5d40af85db85efc109a7b171f728777cc19e672fab9d85ffa8e5f454d3d97c9a8c8b9d5b2faa4a9e4bc12e2167105a089b342d1216bb0f5d85d6c11b6173b069d8361c94fa16f0bc97c5e4c15e233290b9d822ec3eda175b056d82f4c2d766f2ab717c27c42f260a2d049687cfc103a17650fe38209c2eb608db0f138591c6e4a2c3cbe17db0bc2bf2582eb617de93cc99d4c2f8f56820743f8e175b0f139565af05f40fd0600560be3c8a402f33e79a73c103e1eff3be7500be2c8a17ff0f2c825642e5e69cebbe7c7914e79e67cf869282c942c4a1759270782b3caa1d73cf8f229a73c3f2e0bb704478297c145265cf0f099e93c2e5d65cfb007857fa8b9f0a930b118248cd3d169cf84f8879142f267acf0516858b4ed9e4e0f0ef6824949d1d76cf8f2285c943c4a4e8f0af65eb3e3c8a72cf0f129ac3c524172cf8f2282874aa1e688f049285bf42bfa70b2a667c7914145216f905785933e2f9e60cea267c5cec1976175b0f6d82d6c3c4e08472ccb5833e115e6b4ea067c21349d457f4f93518c992be9f088b054587a2c2de61df30ff98786c3bd60a5b1f815ad3e2e5e534f05175cd3ee01e581aa9a7c79142df2092f2a875f53e2c8a17ff06b982de4ca9e2ca924db5953e11160a8b0f4585bcc3be61ff305258786c2be61deb052d85ffc683208c30661830744d0a3385186f5e93e989e17fd042b85edc191e0c1f0b2f859fc2dfe163f05da9da3a989f7f8f046f82dfc16ae09770bc7857fc2e3e0bff059f82ed4a72e44b339875fe3e2c8a17ff06b99443cb21e2ca924c79943cf71f08010bff879443f060ad10fa09cbdc2e420b2124fb831641132094b05a585bcc3be61e1b0ef5898f41185498f8f7885b44684208510b04980dc5042263d13a453a3ece2e0c26bb47d4e5cf51e0adb0fc3985daf51f0a672d8756a3e18020a1d0bc38211c188e175b0f6d8576c16b61e27065d823ec16820af10f509b7a42e31588fab3582d02d11f7c5729cb8f00410ce0a670bad82b6c2f0e0d2738cb53c3e18aa17870fc385d6c15b608672d87cf004e92d6b0f8b5d9d95c1375730f8f2282dfc16ae09770bc7857fc2e3e0bff260782cfaaa1f539722075943e628a17f317228a042b21f160b1c3885bcc13d6263ca887c2a2ca01e37e0a087c5e4c13ee0d0f06c7963429c1f09f10bc9828b42c5a0d0f0f3f835fc187e0bed05da9483e3f8e0c270bad82b6c16b61e2724075303e14520bb529cb85be4881f700f3a4b942cc15b6480f8fc39665ae01f7e570f225403e49e2263cb007c791419e653773dfb8285c3fae1f6f050f8347c14527d36bdfbc7914143a6df70b2e8797412ae1677069f82ed414527db6b6fbc79149dee0bb5059b8203c112e0a9f0f1f828a4e66d49f7846582b2c13e61ff30455821ac12aa395eb77bcdf8459514ef78f22828742f2642f70b018240c18ae1fb705149e2dae5ef080106c08a5e41ac142f7860087914143a50f704d2836941a2e1637054f828a4e92e0adb0fc38778418a950f78f22828a482ee43370600827c43c8a0a1d0bc994cdc112e08410684949dad6ef2f0315b952dde2ca20c511c7054dde13e21e450bc9828b42c5a09970b5b8343c2f3e1e7f06bf830fc176a09f90af687f1c9c6e0c26b0bbc349cb32d41778600827c43c8a094106a0878c412621f090fdb859dc166e0bb504fc8991411e1527784fc8f6144c8a1de10efe9e95c15e216f10b2a82b6c2f8e0c2705338cd443fda0bad18f48323417a609a70bd39d4f43f66175b0f6d824ec140e09870fbd82dc4192a1fbd058c85f6410f143b78efe82152fb6f09f911018269c174e175b056d82d6c184e44b3040e85eb4580549b78400830742ffe6b373f1b87b442da260b70b2883144c06e2b393e5b8260c5e06099d16028346c1b021df30b25888a2f96f08010bff8230c56e60d1b06c0877cc2d823b5cbc5bc27e43bc20acf0f2285d6466fa6d3ab05bc5e6c3f36085b0b79827cc3be6178b05258212c2be61deb159c9119ad66f160b340d9c06ae66f09f92e1b54cde3c8a09f9383950cde9a6e1e44be9bc79148a6e09f7269bc203c176a09f9329bc7784710945378f22827e43c8a42370b7782ed4149e5e370bac94ceafc6f46370b68578de2e0e0887271bc5d6c15b60b5b22599e95a8c6f1ef11a1082144c06e2b391e5c89d2450421608a11bdd99c176a5c378ef092f5c986f52eb3f429a1ac85b65c45056d82bc42de21ec70be38309cd5016037840087bc43bd60beb0ef987fcc151617f30b048a0841b017bd78f2287ffcd7af1759046752f5e3c8a175906a754f5ee72e7c56b1ebc20049f2e0c1cbeebc27c42f26175305d6969ac17d955d78600828741176) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaef28599ea3c15b608bb05d385bc415e2dc817140a8a041ae6bc80f140eb2057901a281fe40823bcc8367c2efe40fd20579038d01058f772063d5a7dab16ae820735903164504bc8fa04155df4818f778fb9415626b8304f7792070c0298810aef9906cb036b8818f22b62062eb20ccecc40e98042c8a17ff7280aec0416aa64db040cafc041ae680812d59af80301031e452c359996b7e03fb01332da5c04a23eb7011bf08b2a4d5be559edb80c58bcf75e0caecb80c7f7c8d2e5e9f06178b2a4d5bdfb01ad59bf8037603eb01066f9906dac01eb018b2285ffca1667a8f056d822ec174e16f13be7a3405fa020d730fef7f406ef9e8d010fef830bc4cca45cf06d882b7b1a033dc106c98264cabae16a36080794062c8a0a1d0b6287b141032de012d59bf80419be50b33d478f70415b655d7045d82e9c1b3a09936080c278c84d67596ff00c2d557c0339c5349d77806ccb639c52a87b5804ecbe1e450bac9ab7c3f1dd601bd27828bb2c03765f7300d936c6289a6018400a20043de18601840087bc4152aec014400a4004558a763b690082b6cf51e0a2ee900c22ec2de20af10f588c08b840309f105ad8a0946292175b066496253d8030c1d05c985ffc3ffa080306db85d0c3c360d1b0b8d8ab542de61df30ff98598411160d2b0585897ac2f2988018418830c4146216313f6f64006ec762c710517942ccf51e0adb045d82e9ceb2e16bb05dd85d6c2bb61fc70f338dcf2d7ff16450bff835cc61c553ff8f22833e4a23e16f1373782bc2dbff1e913aff537fe15622980baffc79142f5a1f0504a4517fe3c8a17591ce29543c1a9d49ff8b2283074172617ff0b6187b0c13861e5304a9821dc131e0b5f048e8214c16b24e7f0f3c85b143d8a16b53abf91dfc16261dff050e85e4c9efe396d05ad8336c13b6175b056d8576c134e0a6705938f704beff0d93244f8264a9eff48df33bf5ddfe85b6686b3b6d59dfe97be0bdea3bfc5ffc2d361e9b04cd85bcc13e61df305798222c2c36090b068d9899c5ec1757f8f2285e84b2fe1dff30cf9bc5ab2ff17ff313f8c3842cc20af3156a85bcc19860a1b295f8220a9cff7cbf0bd08c9f484fe0af30b7985a6c11261dff3cef911fcc4ff647f05ef509fe61c20bdf3def87912d8ff16450bff87e0c1b0a0a58b23fd4f7c3c89447f8f788791461c208610b3082bcc3de615f318ea85be42de609f30ef98224c2c161e2b0535833ac17560a8b0655877fc595252bf049f82554d1be0ad10488926fc17120d8905ba85b3c2d7e17592115526fe13e21fff1c7085ab41a924abf04ca825d43fca16bf0fdf98c9c3d5a54950b4485ac490594abf8b4a9299c3e5d52bf8f2282d54c33e693abe5fc20042c8a17ff193e98f7cafbe6d3f06e282d14118a2ca905e4837249232088b05458224c2de61df30eff8582c3c561e1b0af985e54172a0cc30bd2988fc127e0c65046a8e38411420cd0b69fc5ffcec7e0af30af985bcc3be6160b0f158286c3c360a8b0f6885b44172a4e3f0f1a8220c2e854e3fa99387bc2ec7f08013aef877fcc07e1df3069585e542f4a623f390f824fac47f0801364f859942d7e1ea306d887ab4c64e513b0ffa8e5b43e8e38253acb520fe10021ed13f4f85b42c07f0801048582a2c2da20c5106c093f34993d57df8f2282f7c3bc27bdfa5ef8784cc33e581aa5efc79143bfe53dfb0cf930dac7bf17ff045a826d41b6a093f334f82f7aebbf16450bff835cc9ac60892bcefc5ffc116a0db53b3382f7ae3bf1ef704779665c15dd41df85da9cb3afdbf16010580857c42fe26b2abb6fc27cc119646deb36fc578c8d9946df85e78b9643ca20a58b56fc20043de216450bff87e0c6fc238710f2882b442e220b110b049cbdc1b0a0b211fde5637ebdde0c1cb46fc79443e5d48df8f978bbc43ca22e70b06fc5ffc15e617f30b7987fcc3c561e1b05f5938e2cebf09f10f229757ce1de1f85042285a24915616ed287587f8c89dd5d5f8f22828742f2617ff062185f142e0a0b052e4b82f4c3dda33b90ef1829cc2f4e084306de9a212dcbf17f705da8203aecbf0b930bff9936cf8be16f30b058786cc4ce0cc30f459a9ac3e063bf0be2fc222c2f36449eb62fd7d3c59514c5f860e95b6ce5b60b950f68820544f62160ab42fc2bcc2be617f315b985bcc3be61ff30f0d8d7cadf3f0bcf172c879442da23f59052c51e7ee30e0800bdcfc23bcff4e0aeeb5cfc349c174e41b2b9cfc5bcc2c163920b1cfd767c873f0adb066d9067abb3f088706138cd44f33e1fecaacfc79142eb24f1f2f8f5e67e13e21e450bc99b99c4c620c731a165867e2eb216cea0cfd9a5c8e2d7e9f8f609f0eabd3f17ff04da99cbc8d2e26593d4f59a7ea166711f29eb5ea7e59526266ad4fc300419b6177b0fc38349cb6360b41388f9a3bc16316c9fbdb783602993f1ef10bff858242d6a2820a24fc2e4c2ffe6267348d89962913f16a30651933aaa13f17ff0b5a8794470e216d0af8fc7914de3f17590fc753c7e502237e11c389899c1a9d471f84ed8c21468f15b1fb0ab87912d63f2ac50fbb52c7e19f21e44b98fc79542caa5d1f0510828f4dd2d5d1f86009547c1a320da105a05547e143a711f0f2a859541a3216e5248fc7ef41ab9711fb6f482872a23f7eb3056d8336cb1557e1f85ad8336c13b6175b056d8576c134e0a6705938f7041b26663304c95c87ef6de2c18a90fc25643e5d621f8b228351412f20b79042c88ca43dd1741f86008287414d20c692c475e07e17d20d5cac0fc28742f26099306c9834cccc660bd3340b828741b3a0c3d0ff482462afdf1edb0b3359fbe143a0b5b0fad8276c2eb608db0aed835ec3ff616070593957bc1aba1de93b9d85c62abdf69ef050e597beb8661f18a2f7c2edc18ee3c00acf7c5ac4129169ef85348dc743e3171ef860082bc4ce5241ef8f5087fa2fddf220305ff57bbe172a72db1e9953bbe105a0d56bb77c20b43ced56ef8f3b82734b9dd46ef85c982a4c19266e330b1199e8ae5df1f83062c8d7a4119633f11a0c573be96de) (ReplayFast.packedGroup 6 0x1edb0f138211cc1ddd6e18600827c416b616bb32d971b8614c6646ac370c5ffc3e06f860dd70ebb04c9b630e0cd70c2a2c5952603ed570c791419e6c86178309153365c31e45054aae58589c21dff0679b338305c31e1b0b8d85bcc3fe60af3044582c2dd0c1cce18f2287be4a7bdf4e18f0d85c6c2de61ff3044582c2cd8a9c4e18f22aa38413fe0cf30f2287be571024c36d470c791581c20b1f0679acf0361c393c173009efdb21c364db18a2abb0341c3173b3acb703862ffe081976b09077ddec209b557b07bd8697aeac60d7b0c2d542c8a1e450bffb75843cee1ed70f7c877f412b264ef0f0d85bcc12961f4b216594614fd0a686b2e2298e7c15b61ec70be382a9c14ce17677e3099d7c2baddd61d63087965e4c1ed618b22879142ffe092506799c03c3cee08b505da82cfc16b2fac16c10832bb72c31e1318b8820656cc23d190f22b3985c2c216f93807a2984b035e161b17ea058342c30b93756085ffb02c31e450b7c93abd30c2b8815930beb035cc3582f0577739869d5e1e450b12917fb6cc308b505daa318558c28a614d30858fc1a6e093f3fc7828bb34c3b881653090b2de4c1ca61b0cf8791314c377870f227c9875d82b261ec1097c7ba4c37d6b0f8c649862ef60d27158e9c47cfad5826186969725bf8c316450bff87e0c3ca2168513b06b1863c8a16f97860631863c8a0b251e008299c15b60cdb3cb7691862d0a2340e230c79458181846198a29ea7bf0c30b2d1f386e18618025b2f04f8661871f42b7a0f430cc5145952479ee430c7914124a766af830c7914124a3c0104338299c3cce175b056d8576ca28dbfa1965485ad48efd9fa18bff85ad4d0be31453ea763e8619b67c7b61006de8613e293a155d085cec11762fc10bad82b6c10ce3c01288f9895c8519aba18b7882bc4cd02428d288f9f1ecd67593a18b5d87aec1776175b046d8576c2e761787069d8361c3cce16f105788f004a23e782f2146656863c8a17ff7490859cc124a0b251e00833cc2ee608f304338319c14ce1e670bad8236c15b615db0b9d835ec3cf60cdb069382eec2d6a0c1d05c9bd2842d861ec30f298254c10ee098f05af8247410a61dff058985a6c13360d9b0b79877cc17e6088b04858346c165616450bff82d645952696323bf82f7c2f42eca1b88fab2862de2171918a09c7bbe94308010f78b428410620c310518858c418121f57061b836dc2c020b010af885fc472da6b2af850c7ea410d26fece850c5914183a0b930bffa1c843ffa080306a98323c2cbe09ff06a18346c3be6099b05acbb0042bbe44b32a4a99ca4cfc587218b2285ffc16b2cb210f7b82dbd5643396d3acb72c87e64293c0c590d12cc3fbdf3218bd0b14859a42a621569089164a92a6729275782ed4167e0baf3fa7820fb5a4317f73acb7348618020a1d04d283694153e08df52108e16c113dc521bb1d9936c628a410f6c10820bc9755e9218b2285ffc93fe3d194d10a60843eae1ef7064782d658c42e6213b1daf886c9b631454f10f60843eedee2185bbab8863c8a0d05170c826443d31b6218f229855d2c433b3d2ecf79887f442a621b42f8c3838c43aec1358fbe8862fee600f3d2787ddb34430c010b22828742ffe09a506d2830dc16de165f05ac8e7ccd0beac21044fa70858842aec0ce10c2a7c3bc2a420d610c591461c24cef2c6fba70498be711b06e4980db48430bb5278771086ec7664db18a2ae086105ed821b77b9ab7b304316450f2283074172617ff7120bef043ffa080306a9836dc16b2174376008786c2e3615df0b7987fcc176a0af3044582c2c2c7e2ca923cf85e842df2d88178607ef0662e2df417fa0a4b05e781ebc184f58b7e42de60c511d8e7cf072782b3c1847787785618193c18bffba704a6366c5f0400830742ffe16d1062885944c06eb9c10b798786c11862f0304c18296c133a1ff32d6d87a2ddd81b9c1840082bcc1116eec0f4e0c20042c8a17ff04b983714683274850bcd8296c2de61ff30b0587a2c2da20c510b28bbb06993e0d80d760c5914c9b6fac106e28d0642f360a5b0b7987fcc2c161e8b31337eb06172617ff3b2f8b2a5d583088b0f459a9ac2de61ff30f0d8296c63f992c18bd0820656182327d4660a4d05d98239c505dab5803d983600f1ce26b306164272f6e660defdce61d8cc18b22879142ffe0b555c60835cc1b8a6adf40409bc7cd275b8c1b2778786c2de6088b16549ab7cbe3ef0c1b49d9996b61831e45047785be4189e17593965703062ffe1f83062c7fd063c6e1de171a077d06152a08017ea085e8410c2166171a08360415e61ef30af985fcc2de609f30ef987fcc3c3608cb042d82fac3de20b9335bbacd0617f21ff9236f64d06e136665af1a0c7bc43c8a0c090b7ca9803fa8308010f7887914183a17ff3677bb90410620c310518858c4181216010580857c42fe216f92f658e7cc2f2a0b95040a8267413d61deb0b79877cc14560a6b0f0d8216c16ca341906618230c61ee5db2f720c7bc42c8a0b936320bd90617f21ff9732083714df3de64185e78f4248dbdc641f5209837ce236938116548e7cd7b01ea418b22837146832179b042d85bcc3be615f35fc07890662e2de810bd0a16042c8a9f810f3c85b143d8aef817220b960472da765f29cb8778419bde441860e85ffc152a6cef306fafe042de609eb0bcdb9604e2369d815ec0834ac4da61df3068d8330d670220cb1e19826737f03160b0f15af6033f03b78177c0ce5b43bc253970f1b9c91c1a6db7818f22b9605db0216f94ec0a2e0472da0cdb1aae82b6cfd661de1056f9e9bc4ee18b81bb1d9affd67030b3f69c0d4e5c72d99381844582a2c2de61df30f15877acb1bdbd818bca920fc17299d81a38f8e5b3db03164506e28c9f472da0cdb29cb82b6cab3e5d9ef2c0ce5b43bc253973dcf61606183a0b930bff87ff410060d5306dbbb0042e8615df0f0d85c6cd52e16f30ff9858fc15e6088b05859ea7bbd031e450b7cb08043c8ae4810eeb87fbd8d020b553dcf9906cef0e581ae340c59142ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17196930832bc1ad2096f0fc1a91832d6317ff0f8785a3d7962aab105c782df5b5631e450b7c87d64ccb5aab18f22827e4a35656670bda944ecc64e1f5935339fa1485b60adb205d6f2c63c8ac4b10b07aff45ca6209f94658d8c9d34626a66da58c5cec1576175b0aed8789d2161c4b18bffa62c416fa0b8f193eb22c331631e457058827e5916354952fa2a5784157615db4858c7e9cfeb5e0b18f2282e3c2df23c393bcd7fcc62f42ed317798b87447801ef318f2285be5ae62396d04f0a68c419b5d7318f568e5b416b60cdb0bad82b6c3f8e0bed047687db413e2179304dd821ec14ce74970b4482f4c2d62dde105ea8e5b416b6175b0b9d85d1cec15ed318f22b24c43e1e168f0b07b94c419e609f932b3794c63c8a17ff05c782df4189a6cef0ffbaff442ee608f356e8724c63c8a16f958987c4c79fc2ca30d898e04c42ffec131058fb3f85a461c131fb188791302631e456718b98c5ec629e318bff877fddfc2d230e718c79156c62f63186799959b6c6317ff04ffabf85a461e6318f22ae8c419e617730479a57437463bfd132b3b28c334630adb7518c5ffc1886413ae518c5ffd2462083f78e882cfba4630b7d4ad0648c62ffefc3105be9c91dbfc2a430fe18c79dd4861bc318f2285ff4176e088f040f87bfd7ba20cf304fca7f457fa21e3f5218eeb846db209eb0ef582fac2de61df30ff98582c151617f36de87c0c63d460d92d818c5d1468321f9b062da80c613e60bf3046585d2c4ec1bfd185aa87ab543a19fd1d5e8a57857fc236d904f5877ac17d616f30ef987fcc2c160a8b0bf9a6f443c7edbd198709ea7b37a31ead75f082b3b57a317a15ff08db65e7a309eb0ef582fac2de61df30ff98582c151617f36fa86f7462ffe15ff05be8b1c42e5dadd18bc9ad7452ba216f768e86d7462f26176f68e8657462ffec5d17ce8bc1838ba317ff44e8be7462bf20bd7060f8247c2e3e0b7d163885f3b13a391d10bc97c74616fa0c4d4ad074747e0c291d185e9b8746f9560a66d0e8c27c4143a17930bffad64410fa92d10b2e8797415a609570fa9a624416fa0bff193e8880c134e0ba70fd385d6c15b615db05ad8371c184e0abb1cb682fb4b4d60af0c968c300413e2f4d105f0828443c2208e70b738305c122e08570f2bafd45f521f4d1dc6885ff43f2e0bb704478207c14be1eff5fa8a4c4371a30c01050eabd44114a09a506d28785c186e15f705b787dbc2f3e165f05afa7d44113ebf51f7c88db63bea32ca979c867d46176a2719042a6bd4722a2f1515ba89383c3dbdb7518f22bf244162e0cef0f8f878dc17be15df047782fdc2df2f8513b6b87f7c13d615eb0ef585bcc13e61df30b0582eac15160cab16548255592a20c016ca882b6c19b608bb0bbd82d1c118e0af10b3aa5f8416821ea11ce285c63b2a30c2705f6879b445820c2ee4a8c5e84931e0c2ef8a8c5fdcdcbe1de12d2b645462ffe0b7d193eae9443c520ae70fab87bdc3bee0c8f04c78db6413d61deb05f585bcc3be61ff30b0582a2c2fe634610fbb6e94747228c51040b85bdc2ede0c1f048f8db6413d615eb0ef582fac2de609f30ef987fcc2c1608cb05d582a2c195617f363c863147f0a20d5727ab879dc163e0b8f0eff827fddf2276d6fc28d8c9ccace6a67056d8309c14ce0bed202b8269c1b4e1fa70bad8236c2bb60d470fa382aec2cea97e149c89333bdf2309eb0ef582fac2de61df30ff98582c151617f365c869e4668c217cee3c8c7bc41726b34104aab2e45372308b70ff29299c3dadcb9196548c385e72316d127e6b4e4618a26036c9c8c5bc42d62d6e0d1c8c27c42f26162d0f1682dfc17da082706138236c15b61f470f51b5f836b2309f10bc9bdf85dd22162d04cb82adc121e0d0f0ef782e7c2f3e167f0f3f825fc1afe0bed0fe38309c2eb60adb05ad87e1dbd22bfe10f6f77a46176a44b337177ba46180209f14d48828443c2208e70b738305c122e08570f2baff85f52317170bb282ed465a19a91ea48857e417ae16f704fb85dbc3ede0c1f050f8247c1a3efc915ff0833bbf9230bb5040e87f1c184e175b056d82d6c3c4e1f8722599565ba9230c01050eaf445262298916848826941b4a9c21044f66246143a179305e187f0c2fbe679705dab9783a123df1160488323c131eef10e048efc45de2287110aef6fc470e220bdeef88c78a5ae220bf6f788fdc443eae1ef70efbbe883ee23c7110f8fb5c46176a6a9719a882b6c9eddc711fd88a6c430e236a9720ef7ec4611de0bb5354bab98336231e450b7cb4c443c6e93c10bd08e715cfc1d31185da9447b26230a1d0bc98580c3c061ddf05da903bb7a230a955a8885ff4176e088f040f8297c3dfebfe0da88c2004183ac91104c0824a41a520af70f8785a3c2c1e17770bff87944e5ddc9118400830756c220aa50b52835bc18be095f0bff87f3c3f064a6706d582eac2de609f30f0d87e6c69a5f6118bd098f5b6c23f2114ad0a18457422098f05afa88430c230c8f0b2fa88437423ca115508a88443eaebfe0d508c30dd7fc1ca118f7b82dbd8421f2118561831dc3c3e16ff1638822bb442395a16108c7915402209f95608944ec72da619f73f06b046183a0b93720887ff410060d5306db8a793c8231e455c08944ec72da577373f06e047902293c10f7885915ec820b92e408c7bc4172630e10f79827cc1196b341342f680479fc2efe157f0b7f857fc3a62149e077f86116e0c4d0f3b7bf86d0a61dfed7f0dc14c13fdcfe1858f8313413ddf7e18bcb8295c94b5d7e1abcb8b5432fc309b11d0179f8613e272ed332d90b6cc64e0af12ede85a2337c308ef49e07af8613e2173b0f9d822ec2eb608db056d85aec3f760c277ef088f2417d9fde18b589b7fb7bc36dff0b447778613e21e450bc985d4c135a4f17047685a24190a59eecaf0cd97c9f25e5e1b7b787d1b4bc31fed058a85bb30bc309f105d387e9c58060adb0aed8309c1576217cc4f0c287416b609db123f85d6c2bb617870593978cc3caa16550fb282ef41ab9eee18b9d832ec2eb6) (ReplayFast.packedGroup 6 0x15eb0ef582fac2de609f30ef987fcc2c161fcb046582a2c1696085b0bf98b2a41a5e498f0467822642eb2a5c9057885bc54792d5c906c285a147a42086f0f44829c42d1249a13f22826eb4793080106b482c842e320d8106bd85d043e82175b0568b5b8414a21e891e90757267e02317505288f4834b93173b065d85d6c3db61e270fbd997bb339339890fa17a7263c8a09f97564879143ffe6bd7384d7472618020a1d05c082084163217bd0ff47fb2618020a1d05a0830e42d46781f058c73b265c0a1644c764c30043caa165506108fc3b2d930c01062396a3c2bb60821047d87c63759393c1342f8c5133593165169c87ab263c8a0b253dcb8219c18ce0a670f3385d6c11b60adb0aed85cec1af61e7b066d8349c17760af10b789365c180269c16a64cc50483dd94c9a8429db6bc99316450bff827fcaf8a0d7305be97e13b193bf515ff06632761920ac3063b8357c2dfe25d904576c32610021e45060e85ffc3ffeda49065282a942d4a1ea5041b82e7c3f3e0c5f04af824043e020d1d0b8e87f3d5a92087d05be87d7c19e6b6f1384b85bcc1416160b0535b05242d3e5e455ea495a5c16aa1e51056898a5c3e21bd4996548322c13e60bab25336b5263c8a0b930bffa052419e6c1490b4fa2424bc8a09950f15824ac1a5626d30b79827cc3be617830bcd859ac1a360b531a8887f4c18660974e0a4c79d5cce181498b22879142ffe1f5f06b9b9924e5a6aae105269de6c2d3e0c252b33af9c3cc9316450f2299e4c12f2606b304b989ebb49317ff7824ba1258492ec49055b836dc10ee1e774fb882df45f4a95a0e124c5ffc195e092f5f4482df4e6aa95a0f624c3074172617ff16ccb1124113a1ffd0401827fc16fa33d8e224c5ffc608ab18904bf877fd9092d230f424c791419e6a048e424eab85b3124024f824c7ffc2efe08ff0f5b897641a5da049840087bc43ffed9890418830c414621631055b87adc1b6e08770b0082c042be217f14fb885cddb7126b2b44849e913b7131e45043e8db656de209eb0af5877acf48a16f304f9877cc14d60bab0655ae6243f4a177506118364c134e17a70fd385d6c3db615db056b82d6c3c4e1f7b055d85d64e489b989f9f8a6e43b3131fff7744afa245b32b1890b3fa7dc42efdb1898fffa8624608abe097f44686263ffed9091638bfa273ee208fedf44c7ffc1a5e092f4fb87ba2610020c1d05c9b942410fabe095884adbc5741280890ffe8200c18060a03065f98514165e1fa562448c385591216f30445b6f443c16090b04f9877cc3d560d2b0b6a8365416223438d644c582c3c5616ab1a10836542daa5f670b0a82c4471c1c4898f788591415e61ef30af985bcc13e61df30b558786c11960a8b2fb38d4e42c12174505288296301131ef1060e82e4d486216c30f618270c2d7e1f2f22a287e9546120af30f79857cc2de609f30ef98582c14d60d6b0545825d45952172d3a338f0843d2a0d0d0ba48583346131e454e848d184111616f30535a34233a131e450f05827cc2cd68d098bba85cc42d9e16f10bac94213ca131fff6c84aa4242efe08ff1638834bbb213167f04bf8b1c4125da909cad09ad151213b6f12fa28f70362131fff043eaf8256de2ee090bbf823fc73b20d2edf04c59fc12fe9e099cec824bbdc13ba095304b98242fe61ff305f58db6412feea08f304cc3858c11a6098b3fba8238c13ea0957f8825fc6db1ba098f1787efc177e39d8f504c307417261fe54bf88c3855fe2bc09060182cbc94ce789705d5890e45951bc098f2283074172617ff1b6c87b0c1386093f0f97915143f061e515c0487f142eb293f151f86e0262c8a52eb216d82b6c15e216f10be38309c17627dd70686996841ad60b6b0b37827cc3be6168506a58332c4ec1aff184f5877ac2de61df30b0582a2dbea197f18f79857cc2fe609f30ef987fcc17560cab05f5bcfc494ce0b2f0f978db63e7e30c1d05c98300c12a993f186b593dad3de1a3f18600827c4143a179306868583417621e6d057885cec11760cbb055d85d6c15b61edb0aed820ec2d760c7b0f138219c184e1f7b0fd382fb41b2609930bd682eb42d120bd30f648278c2ea20d5d0550830f416319ef184b5835ac2de609f30b058322dcde1b6f1aa4a97d14a2d676eaf378cd1843f1da6f1840087bc42c8a1e45064085f843fc20c110bcb87e5c14ae0d0106ab8db6419e609eb0af585bcc13e6160b042582f2c175608d1066882b443d2a0b450b629226ca5d642db2e229a1ac15b60af10b788251c2f8e0c272ecf82ec4cd02bf710f8b9f75c94ce73c132d085ba410c60ab90bf36fdc62ffe0c432ef967dc63c8a17ff0f3aa1dc4102e1f977bf082df41aae327d06799959dcce18771eeb8857e417ae16f7060f8247d16e1ab7185beaff8396e30899363f62dc77fc236d904f5877ac17d616f30ef987fcc2c160a8b0bf9a9e43bae317ff5e18bfcc5e0c2f6714cb882df412fa0a7d193e9599d8ce20c1d0eff827fc3cee0b8f1815665c71ce2327d0f229599cccb60c256f38af9c57fa281711e36bc4c52b418171860e87a753c61be71e73887913bce31e45060e82a756c62ce718facb81c31ce396710f227d9c63c8a96b14938a59c613f2e671ab33b19c34ce30af34d70719c63c8a513b31939a99c15b608870f638299d69624f935fe8954ec3eb28cb0c938c79142ffedc7104ff82df42df2d881332d771c7eb621e450bff85be4acce8471643882c7c16fa779b4ad083095c0e2cfe0c238c79142ffe9e310eff82df4ef360c257038721c63c8aedb1332d83095c0e2bfd16518781c6a92a5f454af08d97c2e761f3b045d85d6c11b60adb05ed820ec2d761fbb0b4387d1c1ace09473f59ba8c4180209f1050e85e4c3d5a0bed047687db42d121f5105e985ac486aa2099365587c34161a0b4106ae82fa41741edb18bff82df46db21e7779e87d6c63c8a0c1d0bff85be43eb2dab1043e82df412fa0a7d058f877fc133a15eb0ef5827cc3be608cb05a596a0c2c8a17ff0b9d832ec2eb61edb05ad8789c3ef6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d066d822ec2ef61e0706938d1a5c8b2d2610f38857a4157a3a711c4487dc3c8b30a1d066d85dec1a4e34696930835742bd22180f42cc2c843dd1a8598bff821f416fa0c7d482c87f34129d9059c3cc8778472da1e37058b87c7c17be15df04778336c4c7a0adb04f5877acbb3e16f30ef9822d54f33160b0545afa630f338b99045a85b3d9731db998bff879443f06f4e10fa172e662c9e9d98c5ccc3004bb3e8fa1056d822ec12f6177b06939333c2de217196930b53233b3316450bff82d64199e263d04f5857ac3bd616f304f9877cc1016160b04258232c15160b4b64cc8313d1331c999e0cc8200313331f8f0bff8226415ae1f8316549887d7cd1c1998500834041ac23310df4cc59142ffe17a105ac8b2a59931ce998b2285ffcccb617a105aca6f832d3317ff7bf082df41aadc699d54c87f4417aeea996d4cc2b6c14ceb098f54cc336dca31aa998600827c57a320adb0533be264134e0da70bad8236c16b608074e8cb94642bf20817464c6b266166671ece64ce6b242da18c998bb78247d2e320ceeea4cf9fa4129d94998fffa5684129a176b340d9b333f133bb194c4c833bd61319899d44c85dbd6131a899c44c8205d61318899e84c857e56133a819728c74267de323dc105938576c13b69f194b8cb94637e3309f149d485a233e33091f728c7bc662f26099306c98578dae32091f236675c67f63297198b2285ffc183e0b5912ec85f3bf63346cd0bc96ec6613e21f090fb385f5c146e17b7053b824dc2c8a17ff518c821f5fa31a3198bc98264ccdbe0d92fe8cc2d657fc1bd19869382e9d5a319d198f18834c4a175ad19850e8f70413264c9706c96d466180209f10f1885bc3ca33396d4484694663c6e9be0e28cc577d3ee261450aef6e4662ffe1e3706daa7dc4149a1736e48cce5b419b6355d056d8299c78029d813f599153382330d6f34b5bd843fc3317ff060b8215c2e2eee1986daaff835c333d197bf0738663c8a0a290ef0bc8643cae0a774ad0a3e84aa1e700f288f94ffc2d7e0cbb042687b6c3f7e08475c307c866180209f1560c828442c22a2198af3b08663c8a17590bd483414c6de2b1cce0cc29a470061718d60cc300413e294190f18834c4d17616f0ca0cc79158832d881275771067f0328a6127577e0667a32700f6f007606772c295a0cc0cd399c3c89e819d970a568350330b5b04ed85d6c2bb65edad80cc79141a0a17a93653780661232225129d7700665a820d7ac00cc777c176a1e3edff4c79142eb21f8f53f48582c161616f30ff98252c2e36089944b479fa7e1420a1cd3f4c7b442da21711058892ddb77d39be90f6776fa6b21ee468cdf4d31c43ff608070bad8236c16b616bb0f9d9d65b27d30c01050e826941b4a179f0f2f82a7d4842089ecef4c2f9c125eade9840087bc413e21e450b97822bc3f1ec2e92995930dc195e263d04f5877add78216f30ef98582c13160a8b657482a65f5d20adb0fed826ec2bf60ca70b44835242c121711056882484e5ee17410460826450dd216050442a09842f1186e9be5c9b3a3f5d30c01066d822ec2ef62b1d15819333b95d30cfb057d85bec2eb60adb0f6d8336c1b76a0e0e174c27c43c8a1e090f4487c15b1d23c0164308219c18ce0a670bad8236c15b6173b06bd834ec19b6926139429333bb1d308010600930dc195e263d04f5877ac17d616f30ef987fcc3c36085b2e4285fcc12220b1106c087885aed28b69054c98fa4df7a0afaebb4c30043df609fb0efd85d6c11b61edb05ad85aec3e761f0704138271cb4b58b69860082e4c2ffe1e9906cc87ea41a060b410fa182d6c1706175b05a9835ec3e4e17d3239d635a610ea5d9efab4c2f9cc19db5699cecb55a77cd2160b05859643c2de61ff304a5827ac2e36089964b4820b4caadc969f8b4a25a77a5217fef8b4c79154cd20cf33007b3ea5c9521ddf0f6f85c5ceefdbe69d7349443c931ee4693dc76b9a71cd2082d34ab639a63c8ae4695334833ccc01e1edf6334699a6f49e1fdee334c20042ffead297254b33043bbe1717066f87f7ca30a50855b7882b6c999e16f10f2887e0c2f8e0c27056885b44fbae1f4132d09cbdc1b5e0b210b90927dc7c7d9469b80798e7bc8d308010b2285ffc3ca21f83056885b442e220b11397b82c842e42afa90b7987f2c3c361f430faa87c0c72be4b170435825143fe60acb34656bea7c7521ef0e7d4c3004143a09a506d2829042f3a089f052a85e1c108e0c470bad87b6c2bb6167b065d85e9c11f64ccf227793b5c2e3193a985229ddabc753088b04a587d2d96e21608fed4c20042c8a1e45060e82c942eb2eea904458322c1516168b0b79827cc3be60bf30b058212c119615f30ef585d2c4c7a36d90fc787d3c139e089904a7820b4f7ee1e5123cfb0305e9520b210f1e8ec23dd531f8f0bffbe2a43c260b7d131e9643c931e09eb0af5877ac2de609f30ef98786c11960b4b042d87bc42c8a0b930bff82264129e1fcd2627a32a41b0a0b850b0482d4c2e221f03056885e643e858ca98f28bd2a610020ad11f8082c455981e4a98bc982b4c17fef5290bef7e2a63d9e08010f78859142ffe0acf0f2787d3c139e15e70416adbc42e9eab295d948253db6527bf70b049d19c1b0a0a5106b687e0c15a20b11397b834842e42217f0fa487eac17e60b8add94c2a553191db2984a79efdc2e223fe4d594c5ffc2c160b0b0b7987fcc129609eb0b8d822646db2094f3dfbaf4a63ca21f83176e87c0c3e85ad298bcf8237c113ef52984169efdb6a531e450fff9af5c3ffe0d2f040085ffc3ffef04904ef830b41b9a0ccd057f9355c117e0dbf063e9443cb21e09eb0af5877ac931e16f304f9877cc3f96169b0b2d8212c11960b4b042d8233c11327f3b06bd82dec2eb608db067d82fec13f60807054cbf0a5ab920b210f7482ce41ac60ad90f898308c98e1fc298b22879141726094506c282e147a420b530f968588ce28e1632ca14c27c43c8a17c9041485a23085309f10b22879142ffe1fff74e482bfc1ae60b7d131e8277c13d6) (ReplayFast.packedGroup 6 0xc270f22828a43f9a0bece302c7915b1f2bcf9797cba8141452aa04f502c2e3d65f1aa058400830742ffee6f946028260412520d29059485d5c2d1e1e0105fb82df5380b4e277602c5e34a04a0a4d43b8630179bf21e3705ef87c7d080a178d674cae0142ffd84058bffa5fe5700b263d0f3e827ac2de61e1b0f22aa1641a0a17a9700282b6d24b1e0058f2285e4c2ffe0afb0afd8221c14ce1f25042282a64185e0bd304cc85f4c1a0699c8cbfcc5915c1b216c5492c82b6c13760afb0afd8221c129e1ef104f8879141a0a17a90f9287e1415320c2f0b4487a646fc238710f44824442c120a510568737e6183a0b930bff82df513f2169d0b6187b0c10ee85f9e57c82c4c2d36099b18ea85bcc3be616615338627e709b209f10f22aff852df25d6f069ba496415b609bb043d8221c15ae0d05577ce3be49bfe1f24c77cc27c43c8a0d0536ff90aab2df3178d5c8c79be6183a17ff064e82a742bbee4c905bebb0043cea178d43b872be62f1a9f7120127cbe72d320b16d97cc79dc3ebe0d570eff827fc3fbe82f992ec832bbf9f30a290f226f3e62c8a17ff06b9879dc3ebe0d570eff827fc171e1fdf1a0c8216c3be615f30ef58db6461c2e9c0ec7cc59142ffee659056d826ec15f615fb04438a48581f20b8f06b9b0de381f3c3790b2282e4c2ffe1e7304b9835cc2e8a0cc50f62837143cee1f5f06ab877fc13fecec905a987e6c13e6084b0465832bc10020c1d0fe6b89643bc2730f3465a9fa43c7ae858e1bcc7915baf20d051b5aa95e3baf309f10f2287c9561b21f85054c85a252af2087d712c655e732f20d7742bc695e6139ea859712c615e6139e1de10fe6aa164de2d997984f885e4c2f521e9904cc87e243c660d390ffd8201c2eb608db05ad82deccd2e2cdcef3cc2874134e17a70bad87b6c3c4e1f7b4e0c87c63acf392b90f1f659e63c8a0a1d0bc98580c120615ff0567877f42f520d050f8c8cb1413318a79860e85ffc2f0627010fa1878f42eba099ce13cc5ffc1b6af048fe3cfb8642ffdbc79ed4c94babb8f31fff6a3c828fbd8f317ff04daa438398f30a1d2f199ee5ce266247eea3ccae74f7aef879238b82b6c13769428fc3cd133c2de24717056d826ed3f72175b06bd85e1d40f20b270aed8276ceb2da079850e9c47c3caa16550b8c87d94923d9fb98f13ae0e4e23e96c8e7dcc5dbd6f718fb9ebdc87d7d6f73e7b94d5c75ee62c8abab90bff79ee613e21e450bc982a24161208d30514b16e43c260cf304fca2785ddc20af10b78830059572aeb90bc38211c188e175b0f6d8576c2cf61e270bd3823ec89de0d937f64b4724104217b9058c716e62c8a1e450bff85c7c1ae6cf39043e85be4899e16f105789195c18020a1d4b64ae0e42caa175b04d0835ec2e321f190fde9d07b5d730c013077879542caa1e270493823942eb608db05a087f1c178ea5e0dd5cc35cc2efac4b8cd5ce2ae43c8a0d2534e772ae63bfa171ec55cecae49c1e72ced95cc7914164a69cec95cc79142f261fff04e987e5c176e088f040f8297c3dfe1f7f2017828a5a971f4b98bff85ad57591d4b9b00785ffc2d6a7a4f7ab4712e613e21793685c828b42c5a16b7068785e7ca41e88b98f22877b42e4a15ece85cc59142ffec0b905aca136381731e45679c878a411ae16f70afbb4f65bbb272cee79cc7915967215f90beb87bdc16deeb3939cb85c94a75e0adb066d87e1c1a4e71def59cc7914145272cee59cc3004143a833904d2836942c6e1f6f0f22828a5384183398b22ae8e43cf20ac50b6282de412f2f5390ef0b14e3ea730c0104f8825043fa21f090fb3b38638a731e450bffaa4e415ce1f5704c7828a5afb1a9398f22bc4e41452550ef89cc300413e21e450bc982014180a0a0505848234c2d5e44cf05149333c2de23e810f38835c43d620adb05a085f1c184e67ef059285bb43fd9ba398f22830741726cc390f298295c10ee0a7704c78247c123a08532f1285a6c2de6088b5eec859142ffe17a105acafe8398731e45541c8205c17ae1fd704fb828a530721de10bff85ad4d85db83985ad8789cb32d98398b2299cec2ffda8398b2285ffc16b21e4573ec82b9c3eae0cd70647bbf656fb217250f1283494767a53aef7ecc57851fb209c94eec63f662ffe16b57d106df662ffed7d98fbba5f662d6a7a4ef3eceef65f7b21fd10bdba4b63f7b3ae197eec6ef663c8aebd90bdba4f63d7b31e4559ec87f441452539722596cf6725b2d3d98f22a4f66e72e172529d7b0f6615b60cdb334b7f7663c8abdd9ec0cb77661a4a7aceceecc300413e2c5d90b2087904142216110ef0a57663c8a15e70b7cb08638bb30c010f22828747a32d1d904d28369414529c217d60a5804d5be082ee8ecfeb6527820bb50bd0830043c8a0a1d0514b60642e5208a90fc08203d2c02f26105bb85be448b20b7b046d85f6c13f6ae20fd6cc791414521e450ef0b60642df20b775b1085d6565b3177304799043b25b309f10b8487c243ece08d70b3bb93642f1a1e45051485ffd3f4216b56a6c9e93c13add4d9fd60b608413ade4d98f22828a551b2e0d8c26cc5ffc2d6a7a5cdc6cc5ffc2f426a97199298f5b51b31e45646cc5d642dad88d9b88fb9fa45639b0d98f2285e4c8522e658f06cfbd643c520ae7066b877ddbcb295a14facc7f342fedef598bffa3d642d6af7e0c7acead64114a0a3775ac87f35f6b1e7599e00bc18414ce2b0922597ed663c8a16f90ef097eadc4b1eb59b4b599e4b56b32b9d0600827c4143a17ff78ac835043c62093105988235dbcb209370fe6823c42e761f3b0bad8236c198e1e270fa385ad5fcb245cf064982a4c3e6e0863108f8308c2fea0ce5065b9cde41ab9f159f72ca56852cb2de59046688aa42dbe46ef7f2cc5ffc2d6a26a2ef2cc5ffc1b6a6bfef72cc2004183a0929069482ca42bee1e01632c659663f9a95a0f32cc336ccd2e9260e32cc79142df22a1cfd2cc79142f260b5b066d85d6c15b6170705338f0044a99b2598bff836d5efc19259ae55b0963c4b31de10fe69996b84b3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df30ff98582c151617f33d4f6bd975d82263d0ef5b5715d781b7658efb85e3d0b8a1de10bfb69d9618020a1d41b285ca411521df70fc085e3d0b8a17f745b2c91652c420b7b0fda82ed411b617db04fdbb88306cb08010b22830742ffe8e6504c0824a41a520ce70bab82bdc2bee1e010b8082e3d0b8a0d7305fbaf9942efa9469045a82d642eeec4610f2887d2c119616f304f98202c2c160c8b06b08b8537ccb16450bff82d6528d208b51ada85ddb1ccbd8654232ad9962c8a17ff05acba9943ebe0d570f3b827fc3bfe0b1f4d32e4f143fbdea658b2285ffc1ae6b264c532c21f5a9321f18d932f8994d2d640970f8f789962ffe85c50aef82c5c3c6e0bdf0477a0e1410fa177d131ea2e643bd608b50ef9aa41415162ca95ab4830bb08cb08a5044fa171411bdd8658b2285ffc152aafa504528785c186e0b6f0b2f82d7c105e93e9046f82564136a0d7371e29643ca21ed124d7d2c7bc42c8a0b930bff8234416b2b22506b9b2e9417f21ff906b787fbc2c3e665b131eaae96edbe15eae5d2c7bc4183a0b9372d287ff41406179706db82cbc83be94690b1f822d46a721e1b0f28b6e642de61711044587d2cd8fe1608f2d2c20042ffee1a505408295cb036263d043e85df413d67c570b7987c5c1016160b04dab2663c34b0801060e85ffdb54a0ca5055285a943d4a083704af87c041a3a171d0fe79996c10fa4f573e2b826d4d62e1f830f28aaf13b54b08010bffa1c95b64a08770f9798f7cccb641df46e2821f4127efae9056d87e0c3ca209bb057d857ed578a0a99645285bcc1016160b0f0d82b454fd21f430588b7c943eaa0d61064585c846982395ee452c591412961f4b57d48226581820a590f44835a42d0a17191140859bbbe4b1ef104f8879142ffe09110b88858255f520d490b7985a243c361f053ab361c962c8a17ff05bcb4f13b64b08010b2285ffc103241df4a34822d58a4a1601058087b5cb0360d372c8787e0c3ca2263d57e2827ac2bd608990b79827cc101608cb06b082964168a16d0e292e2494145e665b043e898f43bd61df305458b2a55bd18925ac879443cf49ed1259654a4496931e6adf5092c7bc42c8a17ff063e879f44c7a09eb0af5877ac2de609f30ef98596c109608cb05a582265c8d20d450fa29887c1a26f4a91cc48290c14a21633045685823644b16450bff87d7c1aae1e7704ff877fc163e0caf332d821f4f8ae0b3f3ebeb8f143f061e515818820042c8a17ff55e2b55a41a8aafc5044c829643e9608cb056585bcc13e61ff30b058786c3de6086b53f482b443e860b110faa83605df8b1721059a6bf16172617ff04a58352c1696174b0b79827cc3be60bf30f0d8232c3bd60c5b0fa1a29e45735abc58b2282d145952f3c58645a80c42d15d3c58bbeb6063278b0db574e278f17d8f22b3904f5877ac17d616f30ef987fcc2c160a8b0bf9a11831b8b16450bff835cd50b1d5c58ef982a2c5951e5c5fb6282fdb4b8b0bf762e2fdb150b8b0a9548a27e7163d16a1610ff98296c6831e9c58b2285ffc16b2d8c8c4e2c59142ffe0b595218747162c8a17ff05acbbb13438b09cd4fb8707162c8a0dc516548ca646a71dec58bc6af1e58a31eec586dab63235d8b0c1d066785b3c1339f6c5840087914183a1fff0f14824a41a520ce70b7385d5c11ae16f70afb8243c161e1f0f044785a3c3d1e0b8f067987be4783a3c6d64627f316105ad145060085e4ca5d609e1056d90b6cd0d67e852e2282c1c3d8e0c270b7882bc459fecd4505a090f0418e217535f8c723162ffe0db560628b2a4191609f30465b11842eedc0c58bbb87915ba8a16050514bed1465b1ef4584f892704c2d216890bd6971636e8b09f10bc985d4c148a1e09387482eb55931fb4584f885e84105a52eb216d9a1acb88a70ef056d85bc415e2cd45046482c1c2d12bf1906589e114ef09dd4586bbad5142f42fcf958a273516180256ab0f38887336a8b1e4554a2828a42c8ae945054285a1411ee1e4506828bf456031e945e7648e483528b164506a29a32ce73e1f4ad8a2c20b4eefdd1458bda9ddbb228b08010b2287914183a17ff0fff8784c1ae60b7d6622878a412520d2905948339c2dce1757046b82bdc2dee15f7048782c3c3e1e088f0b4787a3c3c020a290b22879142ffe0b5906dabb0158cb21e791e36a7014104a17737d2c8e5b4b999cc458f228307417261fff702282b0c2d861ec304a98295c3cae0877053b8263c16be097f047f828a42c8a17ff05ac836d50bf1e04585c987ffd8f0a0d530bcb8215c2f6e0c8f0b2f859fc2dfe177f0f22828a42c8a17ff05ac836d5cdf1c785f1c2ace142c8a17ff75c287a5dbb09eb858fffa0e141b2e16456ec285ffb670b1fff0ef7a0e1417dde3858fff82adc3d6e83858f22ac21414529d84eec2c2d65dc319d85cac2857e4102e0bd70b2285ffc16b22ac50be76561662e217ff6cc2ba6143fa21f670bebbb863b30b0be10473bf863d30be885592cac614186e0b6f6a426c6162ffeb2850eeb87bdc103e0db56f42a56853ee26fc4ef42c79142ffe178d04e6823343dde09ef1a8a8b1947dca0cc31932879e41a060aaf3bc3a496415b60afb0afd8791415322fed06276ca162c8ad4850fab82edc7b9296f94ad092c7d190a56ef04bc8575c859698854602632162c8a0b7904b09c76ba90b17ff524282ad46f31a48590f28e16c2f1a25d90fbba7dc45f499885be3da4963d10b17ff0b2b831dc3c3eee18f842c5be577d1b0858b22879142ffe1e37058b8777c126e17f7044f85f7c19de17170477828a416b2cd051ce2827c42c8a1e454182a4c143cf2097954828253c1b5e556f0682a496415b609bb043d8221d5df19305d5ac85e3464fac919332d60c16116aa5190bd08c9f4ccb6a9050bc6aad639a0b1e45049282c9478020a67056d8336d720aab590bc68e5b555c1b9058b22825e472dac25906d76a4162c8a0b7904bc836bd620b09f10bc985ffd8c0a0a2d0b1687a5c156e090f05cf859fc12fe0b7f7b02aadc43dbdf605f32cad81615b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e5f49e08b2a56929ecb5841685e3d0b8a9f58c65ac7915716a0b250679823cc2ee6178f42e285fdc3bc2410edc5afc2d43c8afcf930abbb793516b1de1317482c63116bcb3904077c2d62c8a17ff0f0982d643c8a9f350bfb877f5be6a0d25329b77cd7c0329254cf9ac5ffc1b6a25d90fbb73cd613e21e450468bd4d417c208e70b738305c122e08570484828a51669db358bad87b6c3c4e1f7b0423a81e3166bd1c50b8b899147b0a1dfd491a85e4c9dee1de105aa85bc4d1661e55056d827d43d8e49e919a87d4d70c6add55729aa29855269e535a38f85ffd51aa9d81058ba17841b6af135043ebdf83526b9e35409aaa3547389f135d09a82b6c184e0a67163c8cd43426b08bb0693a3403026b17ff054a836d5a469de35fb08a63233c6b0801060e824a41a5217570f87b971456f266970efe9715c7a32c5d4c31aca484a75e0bbb056d8576c1a4e0ba70f338b8847b82f51504c9748d73b0298c8c91ac300413e28c350698824dc3c8a1ef90efe8364c1b4e08db0403a1753186b0c0104f8a2f542f020841068485c5c3c8a0a1d0f7c877f4d73e0d93056d8269c1b4e17a70fd38309c2eb608db0f6d8576c127608070b4387dec108e0abb0514877842de20af119a887fb43caa16550b7a8323416e2600f6f3c82d54184a0be5051e82c641b721638c5eaea3557baa1e44d9eac791413f20a2950e2b1a64928adf4155d28db637bab1ef917108e715f3a9edd5e36abf6a35bab08e76aeaa56831bab085774e27d756c33ed754daeac7d65baa9d5d58f22a7dc413f2c6993d227175702aa1776c2ead31c42dadf9d59490b755373ab16450f628d065912a5e66d4eac20042c8a0c1d065282a942d4a1ea5062f87c041a3a171d244b82d145952eb550fe77bb57d6aa1f8ed76ac7e3d9dab17ff0f2887e0d7fd28a95356f829655f8a0898e36ac59142e8a0cc51a0cb3b2410b60a5b0ef987fcc2be61e8b616a9899ba5ab0c0104f8878c412620cf0e16ac79142eb2b4950fc76f35787b20a66ee6aee355b8f19cd585dd9a1ac2bb61e673dcb633562e760cbb0bad87b6c16b61e270fbd9c47da4c184d58fffbf1e413bdb8d5845aa4f03b1ab1fff04efa171415fda8d58f22827e5303188d58b2283074172617ff045a82ed55eaab7550ffe8200c13fe0d730bbea0b841685af558bff858fc167e177d7a5c6dd57cd2a17feebaac3075dbca1e136eaa85a743d3a0a577e62aad553bca0bdef5aae32542ffdab558bff82a541b6aa1c52975af1e531920adb22a282c1c110e0a67468aa5683baab16450bffa4555e4aa08a50b0b820dc3bee0d6f2a4982345b2aac8e50f8f9a5adec22b0c8ecaac5ffc18860c9f04dabd844a30a0adb4ef28251d1ad191558f1482bdc2bee9de572e2605563de20b930bff879443f06c4610fa58232c159616f304f987fcc2c161e1b064587e6c10d62ca91a0c82b443e8617110f8187d54ecb61608f92ac59142ffe0b59492ac3004143a17ff6bf2b7e54134a0da504ae8785c186e165f522a822d4bb3e0adb0fc382ad4876e089ed22aea155d38a089f4c2aac3857042aec0cc2ac2a7c176a4ef6d42ac21f520aa5d9f056d87e1c10aabf94c82affe54153e89c5044f877859f51ff9585daafe57d38a089eefcac3004143ada950b9487ca415ce1f57064787e0418820b9d0fceada54116aa9950f07b8e55672a087d048c87dec3db617a778186ce57d38a93c15f109b97bc72b0a0f76caa56843f1a17f7372fa1a5561c29e20f6cac21f412320d7b05bd823ec2eb608db0aed8261c2d0e0c4774e285fdc176a0be5064a8778414a9a9958406ac6542bc6ae9568ca6c657232ad195dff0a5263232b1793043e824641af61f7b0bad87b6c10ce17a7233582f4b5d2b087d04c985e9cf4d60918db4ad767c15b6177b534a79a56136ae3c4d34afea543bc22458c34aebb04c01dfa958bffa4f142fedda95e28a8f4653bcaab14d54af8f15be2a0b2ec54ac20042ffe1f4b056585bcc3fe6080b0b058786c10d6f315056887d0c3e821f5577e283583192b1f830f28bcf13692b17ff0fc187945b042c89557e2b91a41132160b058585bcc3fe6171b44b4722562c8a174506628d0659d921f9b062d827cc17e608cb0ba582265e951df158b22830741726e3c504018280c3c3a1e5141708d4e42e8a0a5917448232c2de609f30b0587bcc1916e860d58ac2c5c3c6e15df618a7cc563da216d11a1082c442e2208511c7070c56a5d60adb04dd82c1c110e0a674a6485e8537c28d15843ead853ea2b0a1d244f85e4baa2b09eb0ef585bcc3be6a798e28ac5ffc152a21e550e2bf055422af7e10fbe829f46db209eb0b798582d222b33110bd0a9bc3422bd8c97e62af1e4f48a95a1043e94badb4920adb05838221c14ceb6158f2285e4c72da176105ad87d6c13b67e1f0bad8236c2bb60d7b04d3879ec164e099306c99607c3e4a0873052282f4c126670e8fe0ac30742f2e0db70f0e82c743c8a52eb0597b7b156fca0adb4ad08278472da17610fed826ec15f615fb05838221c194e0a67054c821f416b61f5b04ed9f87c5b32175b046d8576c1af609a70f3d82c9cb03e1f255762add15de89b7e5fe62bba23afcb1fe70f7b82dbd3bca08ef0bff836d4e136a1c5050e85e4d78f249454ad0821f472da52eb05ad8276c15b6175b0aed8299c134e0b272fbf677963bc24c36f6f2e9d942f42b76572f2835bc163e85c50ef0823bbcbcba9e50faf82e3c1aae1e7704ff877fc2ffe1de14d326a796100216450bff835cd43ca098142e28778417eda1e5860eb7b942d3a85c50ef082f7bbdcb1645060e85ffd55ca0c9d0bcb836dc2cbe85c50aef82d64c73e08b505da8d4e5838a163f0b8d899c54fd1aae58b2285ffc3bc284654c72a9395f1cabce50f8f82d642ffe0db531eb6f3970b8a0cdf5842898f413d61deb0b79877cc2c160a8b69c0822d57d31a4e5840082a050b8a0b16fc72c59142ffe0b5944726639610021e8142e2878db91cb0bb531cf623962ffe09b531ebabb044c7a09eb0ef582fac2de6) (ReplayFast.packedGroup 6 0x177f5c40828a42df2a7651e00b2185ceb2086706338299c3cce728d0bad8236c15b615db4ad085cec1af61e7b066d82eec10faaca0db66c7ffd359a0bd70f5b90b2c3c8a0a290b7ca9d958a1a45eecd66c59142ffe1fff462685fbc15fe0d73586687914103216f95c669ef5c3ffed4cd4a14826ec1b760adb0f6d8349c563a711f7126753363ffecb4d6e6a94c6c1a5e7b8f28878b2a3719b16450f2287ffc3cf2097904379af5d3e9a09f0d866c27c42c8a1e450fffadd542df27bd77ba6825e410de9f4df32ca335415b609bb4a1488fa3ee9b1fff0467aed35285209bb06dd82b6c3db60d27446c6ed363ffecb4d7ce28b2a5b7d20d2ee5a6c21f508518b4d8600827c5669b0a110b08a5763269b0c0104f8879143c269d4d0508858443df2a218cea6c27c42c8a17930bff87ffdd29a15f9040283014102e0bd70b7b85dbc2fde0c1f048f82d659d19e94d8f22a293419e60bb50f7c87915b49a1e590692a298410020c1d7b26824a41a520ce70bab87c3c2d1e8e4de2ea87fdbec9b1e45244db1934106e095f54ea8327b8c9bb8810f229867c85968c4ced26cc5c5549a161f7b7a6a937aeaa9cd51490629363c8a227d74e48349539aa9428f126f9fa4119da24d85ad8336c13b6175b056d8576c2f0e09a7053382c9d98f18c4d84f885e4d231a0a2d0b168374c3dbe1de14026b9bd43f8e0c270bad82b6c16b61e270fc3bc1363c8a711f67ba879542c4a5a9f0b729c5cb009b16450f2285ffc116a1fb505da830fd6eaa0a290b7cb0e350f1a0d7306e2b1b55131a0b7ec3c6e6e35131a0b7f55c6abd93371b1e450bac87d3b571b8b8d6c10824bb171b087d131e877ac3be60a8b1654ad2553bd1c38d8600859143c8a16c50f6283515a31a898d05bf825e43f5eb105466a82094144a4ccf0b78879c43d620b4105ad99fbc2eb617d906dc8d973131b1e450679ad814a5d5d18de76a824bb231b09f10bc9aca34100a0c050677b3a34116a2d190b77877856f71ce8d8b2285ffc10329a8d0b8f835cc2f9e510f2c8787785a24a16ef05dab3ee3351b1e450679879143bc20a29232b9c3bb651b16450f22adbd54c1a08b5608687ed4176a8f0d0f3c85b141a8ab48d05bcb6bd419e6bb0cda46c7915fe1adaf57c4683495ac02c08d2f8f7e2363c8a0a2976f28f00410ce0a670f3385d6c15b615db0b9d8336c177644b33acb70236a21e590f48927fc363c8a0cf30514b5d543c8a7bf70bacabb531e1b1e456986833cc3c8a0a2904fcb5d543bc2e819043eb6c33761baa953dfb76c363c8a08190bac85914f7eeedd55a8682d15dda9d30d8f22b6bd41452d50d0f22820642df21de16baaba06410fa263d0ef5877cc1516b50d9654bf6a3aa1b1e45049282c947802c50d84338319c14ce1e670bad8236c15b615db0b9d835ec3cf60cdb069382eece23e6697565070437f9f2d60d1e008219c14ce1e670bad82b6c2bb6173b066d82eed5641d60d8f22823e4738ad754d306c791414521e455c06a503419be53973d4782b6c2ef60d27040ca5fd472da1e1341c285be410fa263d0468877ac3be60a8b1654ad034164a3c012bf7a2993681bb6651e8cbf6a3281b97f50f09877842ffeb7b94bec828bb701b08196c06c5ffd2fea1e1357faa0e144c7a09eb0ef582fac2de61df30ff98582c151617f304da8b2a4c4cea12506176bfd62ffe09b515cea7bd4c73ee7f52f8f65fd664fa81f4f3fad8e7d03ea510f2c878b2a5e62aa125593066fd618021e45050e85ffc3ffe09a506d287dbc2f3e085f044fadbd414521de10b7ca4fa411a209b50f22ad7d44d32a45576f26d7d62c8a1e4506798f004967608df043387a7c2eb6173b0bc39333c14aa087d4ad0be714109a2ca906cfa77641ae2097904d7607d63c8af2f55f7ac33cd9e69def58f12abbd33deb3c015e6a9c03b5deb1e45069290e7df5e9f6f5b435be7536deb16450bff835cdeee9e6f584f885e4c145a162d445c7ebd63c8a172529d776bd617fe08df0affbcbd355eb1fdf657ac5ffc1b6a82f8f97aff3e42c8a17ff447a82a5416b2f7756c7ab53d43cf21de13c35bb7947802ed6105338599c10faff74ea7afe3d4cd2e09db0aed82c9ce23ef0f4fc7afa06410faf0f4ec7aedd5511aa0b3f29cba2c851f7188f5cd3285ffbe1eb1de10f22abdd4124a0b251e008299c2cceff75856d87b6c1a4e2b1d73f48273b5eebdd750f2273dd61802a375050e7ddd62c8a16730ba2833143d8a0dc51a0cb3b242f36085b052d85bcc3be61ff30525857cc3bd61e8b76ba857fc17fefd74d1bac5dec3f0e0d27398f7f5d63c8a0a296ebacc9f4b0d6ede4f6bac287512ea085d4aba8ace4628a30b90b97655d67a32b9751b6c8777cdbeea97531336e5d7d38a1ddf36fbabb0552eb172f0f28b225312eb0a1d0bc9ab9d42cba0bc3041187914145209f93f778269c2eb60b5b1cb6aefa35cebca757b3a739d63c8a1ef9703a7d9d74ceafcf9193eb7554558a5f1ed33ac791410321ef9051487915baaa1759613a822d504e9ca758bff8250c567236d90f2287be504ea0a296eaa709d63c9ecf34c13af1b54f7ee39c4de3ac30043c8a0a1d0fff85ca43e5208a90f738335c13ee0d0f0b8782a3c1b1e1f81040cb16d410fa9bb5503a8784c19e61ef9041696c7c1232c0197cea781d7eb6a1e44d03ac5e3d0b8a263d0bfb877ac3be60a8b0fe687915ef6a16f9465a7ded63c8a08b5372fabd94595217a15a4a828a42df25f1f596ca2d93376b16450f22879e42d8a1ec506a2af6d42f1e85c504bc828a42fee0cf70fe6aa2d37b6b1e450f09833cc105a8cb5045aba7156b69f5b58b14ad7536b6b6e5f0f22828a5baaaced50fbb716d62c8a1e45765aadad43cf21ec5465a822d5f9f2c1b50f09833cde4aae9c549e0ac984dcbdc1b58b2285e3d0b8a09790bfbbead419ee1de1386888a05e4c22458db5ac59142ffeb2b50bc7835cd0b8abab50bfb7ead6dcbe88b4dd5ac79142df28cb5045a9b97c3f6af9c51654b1763656b1e45067987be5716a08b50fbbba7146fc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2ef8cec7f35433aba9d64b682e7d6539a19d8452baa73833b0a1d0bc987ffd5d3a165d0569b4a7419fdae9d8f2285ffc3ffefa9d05cb826dc2fde085f6db685be42d6ab528fd4efaa753539ba9d84f883225a5399a9d8ef0a2a73d53b0d170b1b85d7d46398a9de94e8265d653b0d7f488e74a763f9ac96cc94ec5ffc16aa09b54ef670a770032d678c14ec28742f261fff724e859743cba0cd3056987a3c1abe0cff490e8ab153c39e49d8f22828742f261fff4f8e8317414ba1ed304e98315c3f6e088f052f87dfc558a0a290eef87f3539da1de16eb6b59e5be3b0b5563b667c77dc3a0a95608ea88756e3a1df75e3a6dc763c8a1fff598e82294146e176f05cf87e7c14521fcd64b6912cc19b60adb05338f00571b1b31d8fffb0c742c6e085f518ec7f3537e9c31d8b2285ffc3ffe1de1488ea79b42f1a1fcd061683734199a0aff045f836fc1ae6b11d548e82d541032b91d8bff85ad4a13e531b3dc76a4762ffe1fff051f826d559d9b11d8b2285b15b659911d8fff85addfdda0a7ee08ec7ffc3c5215f7048782c3d3c3b1fcd6e767b87610028e1d04c0a97131c3b1e450fffa8875643a08a5051b877dc2ede1f9f0f8f9a5ac1452c1190f22bf0744ee2082d04fca6323643bbc751562b7073243b0d5f156285f7b443b09f106448245db7d9fc1d8f09a1363783b69576d7a770763ffe09df044f8777c3dbe09370befa6073683b0c576df6750762c8a17ff740e8227c3bbe1edf0bfb82c5cded6981dd80ea4633d03b16450bff82d641b6af7e15ff06c0762f1ac01d0477a1714105a0b1ee00ec59142ffe0b596bf6878dc2bbe0b170b2285ffc105aaaf506b9a0e13afdb17ff42e2a1fb42f2e0db5760061fb6edde4eef0416aabd3b7db0c010fff859043c820be104738305c172e1e577ef6a0fb50b8a082d05ab60fb63f9a1716fef6cf4651baadced0b8b677b613e2e6ed6af6822243f6e09370fe6acbb3abdb179358f6ae7b43da60c570eef85f35bdd9b9edccf6b3bb42e2d99edc4f6835fc3dbe17cd4626627b6105aa8ed7db66c7b7c3da1edf41c287f7bc3dbceed5f76879fc1afefeed8fe6a31337ddbf76d6f76c791566da0a295476b1db39ddb09f106448315c12ae1fcd5476a79b3cddb16450bff835cd35da097705ab9a55d39d99aed84f8b4bb411121fb7049b85f3565dba8ed64b674bb745da17170416a73b345db09f10be6a73b419120c576e76c778592d99cedd9b6a2db56de9aced8fff87adc2e1e085f527682bfd09aa0c2d7476693b62c8a17ff0f09835cdb1aa56af6476ba3b7cedaa8ed8bd0abb0391db16450fff85e34199a0dcd06df822fc8b9e0d450fa282e4cc9de8c2d63708246c16a609f30f2da1b83eedb082d4bb687f350709976de57a9a55bcedb84d5054ab6db38edbfb6d51b68777bf6db8c4d64b685f7bb6db1fff0fbf833fc14fe9e6d04ef62db63cfe0d7f46266cdb63ffe17ef050f8347d8159a36d8f2285ffc11a2b75504dabd5b3badb1e45045aa0064176a1fb55baabd5b62df2996d57b2a95b42eb20aced2b6e15b5811a172ec2b6c59142d8a2ca945c6be71332db1e45056785d652cf1c96d850e85e4c3ffe9e6d05e18208c2da609570b3b833fc3c8a0a297842879133cdb1fff5096ae9b42bf20c170beb82fbc2c3e31715056a19b514c2bfccc336c79143df295acdd36c7ffdc4da1e57053b8247c11fee0ad056d8299c7802a8d54c16789b63ffef46d042b85edc183e177f56368784d7102ac2cd636c791413fe0cf3546a7d1b62c8a17ff0fffb36b42ce60d7304e2ba1b4102e0a170febb02b42fdde86dd9d6beeb54f5ad06d05c7abeb43c89d06d8f22adeb5ff5a9fad0faf87be59759ffad8f2282f85ef5a0d56cfd6c79159f5aafad8f7cb3cd39f5b0b570f3bb6bd3ef5b0af96baa6deb63c8a1e254ad682d5d5de9a7ad8f22825dc1452e2acfdd6c79141a4a16254496b3cd416aef3ace5d6c28dd9e6a1f5ef9d6f3cd5fae9b3ad8f2287ffc172e09b7057f877f43df2e0ad512682b6c13766bd72842a06b39b5b972d18b88300413e2b34d52d6656b63c8a1e135f7a696b63ffebf2d6b5687adc136e0b0f0bf787e7dc15a0adb04dd8299c573a9ead3dcb877f4a10a5c4540d6e50a42de20af14b64a3b233d5b1fff057fb51e42ffe1fff051f826d56199d6ad84f8b42b43fa21f09046b828dd955a0b3715ceb4b542e76db35065d72ab63c8a0a290f22ae2b412ee0cf37156c79143df20a1d3d2b8f61415b60c2705338cd443fda1dfd18f4859543caa230504d385c643e32175b0fde828f491ddb8ad8bff826d56eaa09d728879643c5952498f5092b5363a15bc0ad5056a3cb3c15b0cdb5996682b7bdea1e44e056c2f5c2dee176f46266fcb63c8a1fff0fb38205c1b2edef54796c791482ae1e450b7cb5d532e5b1e450f2c83494164a1fc50612858953659db2d9a8e8b2a3365b1e45040c85d6413ce42cb06bba4cb3665b1f870693bc133265b164f0b6bb74b42bce1fff462685fbdb8f1dd2d8bff826d5ca5a16d70af3ad4b55feab0ccda96c7ffc142ece8d0bf7794b63ffe892d5c9685fbd351a171edc96c7ffd525a0b9774e482bfb525bd80d679a82d5b125b09f10fff87c24136eb5191322825db425b16450f2285ffc3ffe08b5491687f443ece08d70beb828dc136e17b7053b82ed4166e0b595baa8275c3f061e5155e2ae75591b21e456046825dc19e61ef92842b4b53245b16450bffa4d3416b21fff6216857e4182e0bef4530ab0b63c8a0a295fe6630b62f36085b0b79877cc3c361deb131e993bb885b1fff64168795c123e08ff4c16c79141452619f5fe6720b610020c1d0fffa7f3412520d29067385d5c161e1f0f05daa39337f9b1e450b7ca8f333f9b08010bffa2d35779a0a810bcb8355defc2177d131e827ac2de6080b0b05b2663779b1fff52e6820dc2ede1f9f05da8327c3c8a0a290b7ca8f34164aa9d4d1e6e9d947802086706338299c3cce175b046d82b6c2bb6173b06bd879ec19b60d2705ddbb2834b9b1e450fffadb34183e) (ReplayFast.packedGroup 5 0xd13d05408205c3c2e1797726eb54f53c3a0b16ea9ec79142ffe0a9542e2829f46db21f7d06ab827ac2de61ef90b05879149dde21e50514a4453a27b1e45060ead8f4193a0c1f0b2f828a5ec7a85c504ff833cc105a09f95c40a4953ec7b9e1d0aef6d8f7b47a0bd70bb787dbdf47a0cef0fe6acdb3f47b17ff06daa5c63b47b17ff67ee82a55c07a843d726ea17146db209eb0ef582fac64fa16f30ef987fcc2c160a8b0bf9b30f41b6a3798e61ef2bd43c8a0cf310f2879141452082d6baa85d65cde1843d8f2285ffc114afcdd051482df43ebe327d0679820b59ceac11934b5a6323c07b1e45061ba63943cee0cf30f7c87914edde0a292bb9b5d539fbbb7dd061ba78743c6db7dded2ebab7410faca5d0f8fa46342f1a16450f2285ffc105a0a290fef9955c1ae60c7d0bbe85be413d615eb0ef585bcc13e61df30b058212c11960a8b05a58b2a533ba0b251e008219c14ce16670bad82b6c3db60d7b0693972ad14c999dd8617ac774116ad5151ce2aa4157cd1b1dd84f887915cdba39c504a7834142f52d6dd0bd0972ac2ee2498f056d955bc1376087b1b52af783adbb17ff0b5aaf9a3cdbb164504bc836bc2ffe39c5044ca10143c86621ef56ec2004183ae4dd055285a943e3ec15d0faf85f3592da17a11e8c93a5bf9bb16450bff87c7d59bafe5d0faf6b376105a1e450bff823441b6a0a2904fcb78d3c9bb17ff0fffaf97411a2b0dd0fe887d9c11ae09b70fdbbc375278a0936f86ec2a5594b9b0dd8fffafd742bee090f05878223d01bbc5c54f0e82fdb7ebb0a1d0bc985ffc3ffe935d042e831743da609d30fcb82edc3efe875d49e28777b0ebb16450bff82a55253acb5d0be6bf9742bfdcb5ddb7aacd75dcba15fed9aec791419e66df6c9aec7ffd06ba0d970f5bba67306bbad5d055b85e7c1afed41d054aaf1735abb1ef168ae8202417ae0c37063ba15743cee85c54f0ea63930abb1e450f09833cceddea95d6e76878db52bb17ff054a836d43c8a0a2956ea745762ffeae1949e2b2975b839c15d8b2285ffdfcbb0d73772e6f97613e20c890b73ad073dcbb1e137e0ea1715b4ba0819532e87edc3bbe1de14e2e699763ffeba5d04ef87b7d6109ba5dde2ea2973b4bb1fff042f8797d433a089ee52ec7785e3398a5d8fff820643bc2c96d78ce85e341b9a0ccd045fb0e741b7dbc5d86bfa5e743dbd9c5d8fffbe17568ba17fd0b3fb4a742efdb45d8fffba1742c2e083706b787e7c14bef19cfc2ec7ffc12fe1eff694e823fbd0bb1e450bc987ffdff3ad79d0f698274c3f2e0bb7040f87dfc14528f9cffcec5e4c3ffe0cd30b2b831dc3c3ef19d067f63e763f9ac29d5b7ab7c73af3bc79d4bcec7a5c156e1def488e71e762c8a17ff0fffb25b42f1a1fcd061683734199a0d970f5b82fbc15fe08bf06df835cd873b17ff0fffae67410fa263d063e857ac3bd609f30ef98212c11960a8b05a58b2a411320d2f60ce87e0cc43db99dd88eaa47416aac99cf4cec7ffd053a0d2ee4cec7ffd723a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf87d0bbf833fc1b2e1f9f0fff8206528fa09df0b2285ffc3ffe66190ef0b5e7328fb16450bff87ffc1a5e0959613c7e1f62c8a17ff625e859142ffef0bd0b2285ffd20fa0d1f339da7cf320fb16450bff820b43f9a9fbd0aef85f7cded6b7dccfdee171417fe58594f9e73ef63ffe17fd052f87bfc3efe16450bff82d65c9ba17ff041687f342bfe0b7d0eef7aef62c8a0a1d0bc985ffc3ffef8bd5cde8317414ba17fd0f698274c18ae1fb7052f87bfc3efe0b59726ea56f5278a1ddf0ef0ba1732b7b17ff7b5eadd542efa1ddf3007af073737b16450bffb26f41a1ea9bd85aca82f3937b16450bffb86f5637b1df704c79c5adc179e1bd8600bbaf41a820a370bdb829dda38adced049b7baf63ffebabd0fcf8217dad79f6bd8b22b42f42ffdd6bd8b2285ffc16b21fff613cb6db43bc209dedd5ec59142ffe9cbd625e85914143a17ff7e5e85974158616ff05aca4f142fbe1de17db67f2f62c8a17ff05aca7cf3397b16450bff8245c10ae1e5704ab82d65c97aca5d0b8b792f62ffe0db56f9e712f61abe54934f9e7e2f62c8a17ff0fff82f843ece0ae706cb87e5de17b16572eb5a7cf3a17b0d590fbeb9373c17b0c8f5e3a682f63ffe09970b5b829fc1afe9f3cef9ee37557a799f3de39e87a5c156e090f05cf85e7c2cfe097f726eaf17443ca9e08e39ec2005b67a09810afba0373b67b1e45060eaf4f42d3a091f05afbf4f417be85c50eff833cc1452082d04fcbd753fa7b0a954f0e6f4f61002) (ReplayFast.packedGroup 3 0x2c8a17ff0fffb5df43c5216e7046b82bdc161e088f0f478d0753e79d77d8f78859142ffe1fff45be87f44181208e70fab87adc176e0c7739a1a7cf316fb1ef10b2287914172617ff0fffb25f42bf20bf90ffc87f9c182e17d70f7b835bc16de1def05f787fbc103e161f0f0fbf4f411de85c5058f833cce12617ff06da820b567a9c97d8b2285ffdd77a917d0573ac6f322fb09f140be83224122eb41cc0bec7ffdecfa1f67051b826dc2f6e0a770fe6b4714126df67d8b2285ffdccfa1e7f54de799f62c8a17ff0fffba9f410be1e5f0baf8bfa53e79ea7d8b2285ffc3ffecfbd713e82b0c11fe521f4f9e789f63ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b76 : f 76 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 44, 79, 90, 153, 169, 174, 181, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h44, h79, h90, h153, h169, h174, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b76 b84 b87 b90 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3f781f7a1bbd01de06dec19781c7a1c3c003dc3fb80fba1bdc0bdd80f70277403b81dbbc05b839ba1f5d0eae02aec12b83cba0c5c019dc3d383a3a011c021d870703074083837dbe06ec0ced047682db075b6056c1c6d02360036e07ac1bad06d604d6c3ff81ffa07fc1bfde0bfc03fd0efe837f017f609fc01fd0f7e077ee06fc0afd017e0e7ec19f809fa08fc1eadf832b022b4125a012c062d830b020b43f981f9b81f30773401f83efb02e60566873307537825301134109a078c0f7d81df00e3403183d1b81a300a343918091b0f860186874301437c3c180c1a0a0d02060f7ac1de80dea1f740775c06e802ea1e740675809d031d408e810ebc1f680f6a1bb40bb5806d02ad40568196b828d008d43868186b021a041a800d03f57f03ea01ea877541ba80bab04ea00ea87b501b57056a016a8735033561f54075505aa01aaf0f2a0dbe839540ca814ab02ca0f4a83a5012570f8a078a86c5074560d140515008a0f0af83850185416fa0a1402158305010541028002b87f903f943bc806fb02f20ebe83b901b9782b900b9439ca08e400e587d901d9436c806cb835f075941ac80acb04b200b2879903997e06640a65013287190119600641fa507d203d2e1ba40ba50ed20552c1948014a1f240f25e03241d2506928309010960bc403c50ee206e2e05c401c50f620762c1588398a0cc408c5f0da20ea2815141288188b04220fc283e10161700c20742815f032160484088500420f82f00820f028381018160a04080500020ffce0ff807f90dfc05fcc07f03bf201f81ef9fe0ef806f9057c813e003e61f780f790dbc05bce03781d7906bc02bcc12f01cf206780a79e02781c79063c811e021e600781fb907dc03dce1bb803b90edc035cc157005720cb804b9f045c0d9c82ce41a700a73049c009c878e018e70dec06ec82b600b661cd80cd9026c046cf0fac03ac82d6406b01ab302ac04ac879600967042c002c87e603e6607981b9906cc02ccfc153005320899038c0d8cc0a30383204180469c10d000d21fa80fa981ea06ea417503b53c1b5016521d2902940494c02501c52097c0229c385008521fc80bc980f2077243d901d93e06c800c90fa483d201d261b48054904a40f24e1c480c4904240024c1f100f121b880b89e03881d8906c40344c151005120c880489c111001120f08070986c202c2406103a13f83420142402121e08060982820702418100813820203fc40fe037e301f800be873c003c781dc06dc416e21e7c0371821c001c40f600763839f019f4156019630258045887cc03cc7c3660166203310e980698c0a6012620e300631c1460386204300831800c07f440fa037a3c1ba003a21ed00ed182b403d4416a006a38754035440aa012a30f280228821407e47e0f90039106c88264006461e9006910f880788e1d100d110f080708c3fc01fc201e01ee1e0b600a7d013e871f0268601a01ea1063e023ee08a000a10f900790c0e40364205200621f051001108708418400b8307600e6082300030707a003a086d0079060e40064105200620f042003c0821f001f61d800d810f400340e0b0003010e800280c1c00380208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x527030b8189c0b5213948bcac15ac0cf61ee489cac5a540e591d958c248170a2b2b054b03a8466560e5a05c7030b876a22d2b0489084246a560ca605cb031583fcc0b1606bb037d81a4c092605230e8ac158c0da51515831d81aec0f860fd30349458560c7607c28d0ac115c24d21f908e0ac10c4080a047902628739420ca05308df2c11c40a4913e5825c814923bcb0ff905ec81c8c0a7206988f72c1b4c1ff20bff02c18484239cb0ff9032982ffc0d2204f102b4815ac0ed60ff303058192c0a96063b02bd815440f861b8103698100c08211065832982ffc0b96062b07f98162c0c7606fb03e186e040bfa06d30201812bc0ade06110334442962a4a063b07f9815ac0f0607910274454962c820bfe8c92c14ec298a070b02b1845a2344b071d03d644896080206bb03dd811ec1fe6070b024586612378b0401031d814ec0e760ff303858162c17e605cb02cd81b2c350914c58329818ec0a760ff30385819ec0f7611d103694551638d207508ca2c14b417fe0bf3034583fcc0b16069b031d83f6c0b2a07c303b681eb2370b06d30c20875e23b0b073505ff45616084204408cc2c2fcc0b96074b03cd86a160f0212e10e3481e54094207508842c74c40952046902f6811b2260b072d02aa81a7409a91905889882ffa220b0bff03da86a622c0b063102a98141c3392070702a68191c08ae1f910934812c227f305ab02b5853822bf3040102d0811840f011ef98fcc849622df31b1903c046be60ace076702738101c0e0e0687020b81e5c1fce05970eac475e60e0607ac8abcc1dec29d1197983c38145c24811e79829682ffc0cda07830361471e60a9604cb07f98122c0cf6049b0a7481d1227730401026d83f6c1fe6058b02a581a2c09a20be103c0472e617e6050b034583fcc0e16058b031d81dec1fb614e90c68464e60a5a0bff02a584c641fe60ffd0f18470e60e5a05870cec81e1c0b7a073d028b811b227b30bf307f98112a2bb30fd10298467661ff605070ce48101c0e0e0497022b86da43f2118d982a98174c089a0be3023181bd40b251d598396817d40c5a042d0db4859660e7a05bd0236449660a5a0bff02ee85ba230b3058b07ed81eb23f33058b07ed45e660a5a065305ff81df409fa06c28cccc199408a91199824881e023d33076d024e81eb235330757025b872662c6210190c4cc14b417fe0fdd036e81eb236330511029844c6617fe054b036583fcc0b16067b039d873a2343306010396818240a1204288c0cc16440ea11019826d8176c1fb60ff303858162c0a960fcb034585e823dd3184902e545ba6087a07ac8d74c16440a6112e9825a82ffa39d307c30a74c3fe40ca60bff0339871822ed3061503c046da60aa6045303c9814cc0d6605d288b4c1eec09251e698292817e40ba51a69825181eb224d3078d02e9471a608620ff90378813c40a611fa98200856240dd11ba985ff84b440f851da98254874c408fa046c88d4c1af408d91ea9832981a4c0d7605bb07f98182c0cf60bfb021981b4a2e53043107fc819ec0df60ff302c58146c0c56053103bc81d12245304010c4881e0228530401029682ffc094a06a503c181e440b86198107ea467261ff60507020381c1c17ce04570d20473260ca606d30371815ec0c1604ba8ba4c10c43ce2053089a4c2ffc08aa1cd103e1465260ca60bff02c18518434931a910369449260ad604db0a3081ba230930ff3031d441260a5a0bff037681db40d2619d103e1456260e4207688cc4c194c17e6050b07f981c2c0d76188903bd856c23113052d05ff818ec0d760743038e8124a3a13052d032982ffc20120743038e8140c092606d3035d83fcc0cf510098329818ec0a760ff30385819ec0f7606d303318124a3de3065305ff82fcc0a160ff30385818ec0d76077b03a186dc6092604b30369475c60da6058b037d465c60d26056d03d6479c60a5a065305ff8172c1f96062b07f981c2c0b16063b035d8176c0df616b08ad8c124c0d2606630f58c3f4c0da516b1834981eb40ada062303a18160c0da510b1831181b4a3e63070b02ed45cc61ff2041905ff44cc60b1606ca8e98c1cb40952059d0214444c60f6a16308f18c136c0f5916318e1084a842f421c3182a581b2c1fe6058b026d819ec0e761ee089e8c1eb43ba30ff3026d4574609f206d28ce8c7d440f7511d1829181a4a3da3068f027181b3a35a30ff3035d44b460f2a1cd1829d81c2c0b3518d183d683ff40f851f518385814ea2ea3063102028154c0c8e066707f38115c3f2204b10216815c4099a052503998174a20a304cd02e947e461fce04570f00818b227230401021883fe40f0205310250813c40ea11a9182ed81c2c0ef51c9183cb8101c17cd189182968194c17fe0bf30f0884a822623052d032982ffc0b961c210f08c3fcc0efa04fd0e404484609f207688e08c3fe417fe1b8102e185584090a057b027d8182c0916076b033584a023dc31b81087045b8608021a01021844b86080207a10d40453860d521f008c70c1aa40dd110e182968194c2ac204fd0a30861040da5156187fc814b40ca60bff02618170c0efa1c6182b981b4a28c3052d032982ffc09fa18c08bd0c100408620ff90f1081e040e2207a103a884d040de205308950c3fe40a5a065305ff82fcc0a16068b07f981c2c0b16063b03bd83f6c2d811e21821881984328213410298470861ff2052d032982ffc0b960fcb031583fcc0e16058b031d8176c0df616c18dc081b4c0ae6184102e186306090607ac8860c18c4080a05f105f8812c226830ff9027881a440ea1194187fc81bc40bc204d08b20c1e0c0b851a418f00810b22483072d03de812f408d9184187fc82ffc0ae60bfd03e146e061ff20bff03398160c0b851981831d83fcc0cb51e8183308159408a91a81833081e02250306a903b4472060c7604c28a40c3fe40a7206d903a247c061ff20bff07f4815a226030ff9027c82ffc0b0605e88880c132408811e018202848040aa51a018a0081e02240304f303798174a2803050b038583f2c0a61) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ab87fc8151429d2067b03bd83fcc0e16054b028584b840ea1132b8a4581d423a570401022a81e540e8217688f15c2ffc32460bfd0b1e448ae080204550e2e81e5230570bff0b1e8100c0ca60bff028587e8c25ba070b028185bf23d9706f509208482a3597052d032982ffc0d36059b0d4e83fcc0e1604db033d814ec2a9707c307fe8100c31591e4b821a819340da51a4b8f61812c22497072d0d69811f40c3a04d48825c762c17fd1f8b838385d440e6213f30dd94762e0a9606cb07f98162c09b6067b039d8683225170403085981b4a29170bff02a581d2c0d96131907f981c2c0b1604db02cd81cec26791e0b8fb182ffa2c171e5302164682e376604b08905c1e4c08a6072d02a981e8c0b46046d02f18174a27e70631020286be43d26070703338179c1fce1f910216811c40a9a13628879c125c0b2e040703438105c2ae51d738e48818b22ae707c70920869cc3fea16738f7181ca234e7040502a98125c080e07a703cb8174c0f721ed28dd9c68540aa513b385ff8172c2a660ff307fe858523d67044703238101c0e0e04c7024b8185c304510b385ff81b2c3272058b028181cec0b851533829682ffc0b960fcb07f981c2c0c7605db0f06450ce0c620553032383f9c08ae04b1093483f323ba716d302024574e17fe078303c8817a23da70bf9029245b4e0c3207b68d69c18040e5a050702e381d9c0c2e046d098281af40eaa049502ae811040f8205288f29c18c4322605528d29c12540881125383188154c0c8e0fe7022b87e44085a070d02468784a3b270515038a811b417ca04408f49c185c0d2e16128d49c11b42527063102a98105c0c2e0407038382f9c0c8e04570fc8810b43227058d03468784e20a204b08b09c1cb42fc61243022981d5409aa045d07f6811b22fc71659039646f8e0a5a0493034981d8c34d119e38267815d40d9d1ee3830081cb40d9204c90b21811b229c7072d03c48112438c51f6383e18170c080615c289b1c458c0a491d6382b1869222ac704030e614658e0aea192488b1c690c0aa51e6387fc82ffc0c7e07730c314718e3d46046c8a31c4b84303118638a148187a20c71c6902a847e8e0a5a1cb905ff46e8e1ff60587020381e1c098e04970a9147a8e0c02048703e3811040b9207288a51c171c0c2e16228851c14943e47046703338101c0e0e04170f114548e0a2e18228c91c194c34460bfe8f11c171c2c4706970c114688e0a161e9d096e4708e0d0e07c703944608e0e5a12410b4181e4c0e52065d02364770e267a07c28ae1c194c235a0bfe88e1c11f423511ec382a983f9c08ae105107e64730e363a10428a61c2ffc0b861a9d096e86f1425c2199889a1c1014091204b9022c4650e0e0e0667022b879a22c87064902204690e0b6606cc8921c1a5c3706073d03c94610e09220fd48821c520c0ca51f8383b18158c2ff91b8383968185c0d2e046d03c982fb40b251e8382038105a2d07072d0ffa84904083a04528a41c5ff40ea6052d0e8e82ffa2e070bff0f468780c0e0604150d4e84b7435b91e038d7e8480c35791a03820181b4a24070fe50c0184b7425c1180385ff81a0c37fa12e08bfec5fb422391bfd832982fcc0a16163d07f981c2c3a7a16fd83bd81b4a35fb0bff0f3e81a0c36fa052d0dd481e5428ba12ec8dbec3f9431ba0ff90a7684af40bb2111c8f3ec10040a5a0bff0d4e84b740b86045503ca818ec0c2a0ff303c08136c0aca07ac8cdec100438d21bc503a081342357b1945097044af617fe067b03bd83fcc0e16069b031d8176c267b12ad02e1474f61ff2065303a984d540bb214ec8b1ec2ffc17e6050b07f981c2c0c76157903e147f760ef60fdb090646f760d36059b0d4e83fcc0e1604db033d814ec24191add897081e5225bb0bff05f9876740a1518dd820083fe40a5a0bff03b981f0c37521349031d83fcc17e604db020a81eb438bb05650bb4451760a5a0bff05fe81db40ada04550a3686a723b3b0ff30385818ec0ef6171c8f4ec1c2c0ef616748d4ec2ffc0d36059b07f981c2c0cf6053b0b8ec53a40b851b1d85ff840243be91d1d83d6869d43b2a04da888ec14b40ca606d309aa83fcc09b6123503d681a4c33a218408bf6c14b417fe067b03bd83fcc0e16063b035d8176c32e207c28976c1eb43ba2069a8a76c14b40ca61e6d03d681b6c0bb6060b0385812ec0ef606e30cd6479b60a5a0bff05fe815b4399205128a36c194c0d36079b07f98122c0cf6047b0369812cc0a2519ad8f588144a235b0703034187c340da51aad8c828123a255b052d022a87a640f2918ad83d68140c0da51f2d839785cb6389a0661089683fcc0b961c690e16444b617fe069b031d84d543d021df48e16c14b40ca60bff026d8533408aa059b03cd81c2c0916053b023d8170c09260693025981c74246914cd8200814b417fe104903a081eb409a2074b036581c2c0b16059b039d81e54093a05c28e26c14b40ca60bff091286f140d2607c302e183f4c0ada1a748cc6c3fe40bb2068e8f46c2ffc0d7607bb07f981c2c09b6067b029d868323e1b052d05ff819ec0ef60ff30385818ec0bb618d08f06c1eb40a0605c28d06c170c241b052d032982ffc0d061b848806c4fd40da51ff58920812a22feb1c110c2484fe227eb040303e1477d634ea05c28afac153c09ea04ce88fac10041ff20bff029c81c8c0d260713029e82f7409c607190ef281664098207088abac14b417fe0bdd026e81eb22ceb06830369469d60a5a06530ada81b4c0cf6077b07f981c2c0d7605db0d128124a2b6b052d032982ffc0a0604b303d6878d409251cb587fc8194c17fe056b033d81b4c0b0604f90374474d60c0204a903948170422011e358d688136a2c6b072303cc468d60d521554891ac14b40ca604db033d84752206b052d032982ffc1fa606230d1281d0a2bab160503a68672223ab10b103d647b56087204048b6ac194c17fe05cb031583fcc0b16063b035d81bec36e205c289aac194c2a2a0bfe8aaac5e540ca5195582238191c0a8e0407038381a1c098e) (ReplayFast.packedGroup 6 0x49102c8879ec6b020ff3031d8170c241a0703037d81eb40b161e2b03158a2026b03040105f98172c51012981820083fe417fe057302a2853a43246067b037d83fcc0b16054b031581d44092205911440c66dc0f01308187fc860ac5a0205450a74819ec0df60ff302c58152c0c56109a9680c194c17fe159f0e348172c0c5613b307f98162c0c7606fb08064e8060c4210069500c2ffc0f0604e89100c699c093d3c0182968194c17fe077d027e82fdc0986063b029d81cec378a0ff303858162c0cc205cb02cd81b2c337a0454897fc3fe417fe07730b96463fe1ff20bff03c181de40dd11b7f8f6a875fa26ff04750d73475fe3ade063509ef812dc1f9e058f07fc82ffc0832062f07fc84bbc357e12e102a2871a40a9e05cb023a83fcc0e9e063b0f0546afe1ff20bff020c84bbc2bf212e102a7811d40e9e133f8247874fe0802043107fc82ffc0f0613110e1881e440aa20fe105f0814c4200e0779031085fd227bf0ff905ff81064096e0fcf031784c7a2dbf063102028757c38ae06f902fc812c4286606cd087983f8c2cad1d5f820281cb40aa60bff0321813140b7206b90dad8174c0b9a18d905f181ecc0b2e044303ce8708a2b3f065305ff860ac2e3e0ff302a5818ec213607c3031584ecc08061d708b8fc172c0cf61ab6898fc3fe417fe058f097786f74243e05450d0fc5d9c38d1121f832982ffc3bde054f023a81d3c3536136f0a74852da3bdf052d0e95848ac0f2a04d1020a84f440a9512ef85f98142c0d1612dd07f981c2c0b16063b0fee44dbe203604008eb7c143c0b1e04b707fc842bc0f0a062f07e78193c295e04050bdb87ebe275e17af83838141c2e5d13af833383f9c3f22042d0318810140aa6129b0ba8816cc37c914af82a784414091d10af831783f3c365d172f8c6d8796a365f0ff905ff8193c08321f4f03b98151429d2072f033d81dec1fe6070b02a581a6c0a161dcf0350855da3b9f1ecf02a7870e431b615768f67c100417fe07b50b558134408aa079503a087daa3e9f0bff08078423c0e5e1577089b8636c0a9e07b50aab841ac252614c7038381a5c2c7604cf0a6181244251e0bf30345858f41fe6058b034d83f6c2559128f820081e040cca1bdd022a4423e17fe04130aeb8443c0e9e1c0f02a781ed43e59110f85ff816d437ce10db098c8603a381f12930b1b86eea301f1c69084d4403e0d420bff0abb81cbc2bae12e102a786b9c0e9e05b5088b86edc092604cf0fc18494c0d9e07070aea81d9c0c2e163709f3455de226e1a770383862ec355a054e8d3bc1014298e12e903a7877ac0a9e18b70bdbc18640e1d1bb787fc82ffc0ee6111708f3466de08620bff0298812d432811ab7832982ffc213614b7894584c62316f06310c6d87e2c3cb5173785ff812d40f221c3103a8454de080a061905f7444de0b0e19790cec458de2386072c8d1bc3fe40a0a05d907ec81da43f5207488febc194c0d2604930df18148c3ac515d78b6b814b40d1619890c2c45b5e0a5a0bf3034583fcc0b16063b035d83f6c09260693081a815b43de1155785ff81d3c0d6a181a8f2bc515c17fd16578202819f40c7207928e2bc615c08091457829a8782a30af063908514415e0802043107fc8194c17fe0753029c852040af2053102e8810340b6216350f548150417fa07088f8bc18c40aa6064707f38430417ea0ff505e64445e0a5a065305ff81aec0f760ff303858136c0cf6053b0aa58170a37cf13eb05ff44f9e0c02072d026a8764c0ea911e783498148c09461cc28d73c10140e5a18470c63817140d7a047d0d4945d9e0b960fcb031583fcc0e16058b031d8176c0df61a0c8d33c569c0afa053707fb81bbc0cbe0bdf03bf813fc0cfe1da7823a85b1a2b4f072f07fc82ffc0ee619870dc3871a42f8e1047020082ffc0f22078302a881904200e052103108641c09d206a902d5811ac1fe6070b031d8176c2aea05c28be3c10c40ea213410388814c43cf619410aba848a22d8f1c3b0a6381c1c0ece1d7a8a63c115c288d18c78b9d870ec3c020797022b8101c0e0e0567030b8576a228f055502b381d9c080e070703cb8511e3c021d5a8c23c70ec3d0d10478afc81a2c3df218908dc3c152c38620ff3026d855d2330f0fcb0c4384c423d0f14870ead84a4c0e0e07670ded4521e237604048c43c7cc42ae910878202817cc0b9e078f0983c14bc3a0f18070a83c11d40e9d190783b5813ac0c16058b022d81d6c0daa18428a03c4c4438d11807821786fea200f040103c084f640ac11bfb832785bec0d6e050f03a78135c31f610c08b7dc1adc0a1e04d70abd473ee0b2204910b70463ee088e0647020381c1c0ace05070ebdc185c37b5157b83a784a4c2fc61bba8f3dc1004086205db07ed81c2c0b160fcb0345814c4328207808dddc48ec2e7513bb8200844ec0a5915bb8e8a81c4a337705c508ddc10943c020797022b8101c0e0e05670a2d462ee0ece1e92885dc15340e9a1a0a8b9dc11d425261d5b0e1d81c1c0ece15da889dc12940d4a1cda8b1dc14343ae61eca891dc636c387705070ce481c1c0c8e04570f2987e4237b7072d0c6d8470c2bb706010396813540eaa0765027284b6e34a6046c8e6dc7e6c33361c688c6dc616c0c0110db82e585b541fe613548dadc18c40c8e1a4a8eadc191c1fce04570b0587e423cb707670a2d4596e1ff2065303a285ca42ba1145b89258665230b707610270811023f371d9b02a583fcc0cb6169a8ecdc1d440f22061e8ccdc2f2c0c16055b0b4dc726c0c3d1a9b8a8d810c225371bb30ba84726e17fe079103c183f5221370401021881d4409a20be107f085be22a37067b037d83fcc0b16054b0315813440ea20fe10d744606e0b1e1bea880dc13440ea20be108cc46fae096e1dea89f5c3ff42ac51deb820083fe417fe04190c1584b842ed61acb0835811540f2a04650fb5c12840f01176b87fc8151429d2067b037d83fcc0b16054b034d818ac09a2079507f082f842721106b85ff84cac38d205cb07e583fcc0e16069b031d8176c3b85))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1faf031a811d42f322dc9033f81cec2662355098acc3fe417fe3059122c8f1646bd2075f020c82ffc0f6a13ba9e2cc100409022bc9021b491660802068115e481bda60b31731032781d5c096e3b990a8387eba77330bff02da84eec61021575026d8176c1fb60ff303858162c0a960fcb03458603a6d3330810aba8176c4f923e40994cc143c08020ff9029682ffc4032058107f8810240dae05b702d7811bc0a02070102f78af240ee6066f160c814f478a20635020c81abc6842079102b581dac1fe6060b02258152c179605610aa24b0661ff20bff020c8f1440c6a10a50357480664bd23fe985ff8b7a40c7e0737020781bfc0bfe055f1114811fa5bd3044f1af4caf240a9d25e987fc82ffc0d2a30e9039283f5c09ee079f05ef810fc0a3e3151029f83fa40b6a07731e1486e1c330e2ba89874c3fe417fe0419039781dcc0b1e043102968194c68d2077d037e818dc17ee069f09bf8f1440cfe06350bcc818ec0f22375107f983f840b96056b0c7f814c268d307570227818bc0f923c51031a812dc091e1b870cc38699c57531c6919d4c5f1c3a7e3da9821883fe417fe04dd05ee855d409b606db02ed83fcc0c16070b02fd81aac0ed6046b03548b1440a0a06850d1b8184c4522194902a181a440866060d02984eca60a420fd49594c194c17fe05ab03d5811ac0cd60ff3030581c2c0916063b03b58176c09f606c314f88680a54530bcb1e88810aa445307b519e44f0a655e21259026d8176c1fb60ff303858162c0a960fcb0345890824f93070b07e5871a25793069510e44cf261ff20bff020c8cc425b930ff902a2871a43dd2179894e4c2ffc0f6a331090e4c2ffc0c7a060f031783f3c759332c902a74ab266992198c9964c5cc40eae04b702c78ebc2699305cf18a481d5c419205ef11a4483261f9e060f02a782ffc0c7a062f1338812dc482123498207818fc0e6e05ff037f811fc3932059e98a4c1a5461a20707032381d1c084e07270333843044892298907e78107c7d1124498318810140aa604b902448149468e206f902d4812c408d207a903d88c0240c6606590b1b87a0c0d4d298987fc82ffc0ee6072e9f44c10144d1204b9038749a260c62040502928d1c40df205a9025881ac40f1a048f0200814b45012075d0b1b81d5c0a2e078702c3894241fe2040902db81404382925098200818040862072f025b8113c330e1b870e34814c42682069102a881b840c820671080382f442b09280983878c0260c620553024481ea408d207b10319819640d4e05a702038181c1ff606c70c6d874d253e3052d05ff8160c260206c3028e819b40f593af191a882ffa55e30bff02da8878245e30fff05e74f3c60e0e05070c6d4d3c60a5e04d71c78c19d40d6e0757020281e3c0c9e050f15388a1c40d8a10c102238191c0a8e0407038381a1c098e0507030b8636c2c6e33510254499c617fe04b50f314a9c62f6e04049938c780408ae070718684b1c65aa219949a38c10140aa6194318684a1c63daa3fb09838c153c0eea06ce9fd8c1adc0c1e33b102a782ffc0f6a12fe99d8c1a5408020ff902968194c17fe30210aeb81dd40c9e070f0afa81b3c32c61a950feb871a40d7605bb03dd83fcc0c16070b02d5815ac0dd6041b026d819ec0f16052b025583fac0876071b035489f440ea6283103d68123c37020583027c872d40e861fa9022881a440ca204ed03b681e042e9206d103604a0c60a5a0bff025687424363a05b5030149f460ca606d305e98148c1ff207c9156881a3c3da21057028c8fb440cf2048e9f68c10c41ff2074503ac81ce42bb12ad182028154c61a2070703338115c3c0205d302fc84f9261a305070c6d8d4827ea319950b1b8538a6ea30bff03c881e0c47c206c299a8cb5440e1d235183da890427aa3281118104b5465d82072c9aa8c13440ea20fe105f0873ea62a306010396816940f4a05df07ef81b7c628204de9928c15d441212251924882ffa78a314870fd74b14608020ff905ff81e440f06055103a883f8417c210070310814846d220ff3028d818ec0d860bd502018610c2cb6075b03028162c09d615d29b48c10c40b9605ab02b588c440a6122918200815443e020be11d00492460f2207830e5a8100c0d852091832981a8c76212f11824c81c4c084613429d88c47d42b752b118e3c83fe266233911120848c460d5218fe9e88c182c0916076b03358638272231899026d8176c1fb60ff303858162c0a960fcb0345871a425c207510a31812443cf5241194a08e9027023104b1e204a0460d2a3ba103178a7827fc3063b039d83fcc0b160bf302e581b2c704123e1831d81cec1fe6058b02e581b2c20c529e187e78163c5dc121e18c15857e461012ee185ff81f2444c2137f03a7816d40baa0ff9020282ffc74c2040f033b818e40cfa0fe90f2b818ec1fe605ab02b58774c29461f230f5986e8c3f5e070703738179c0e2e045702ab884842dbe05769d30c3fe417fe04191d10489861ff2040505ff817140be614870207818d408ea057f020c8b4044282059e9dd0c5cc40f9228a103188ba840e0e064707f38115c3c0212530216842ec33c52ea1830081cb40a0e0767030b858dc27ce0755026a8678c0dca05e5096d4a2860c6a04751f9048286428215369f90c194c0c5e074f11908134c17ee0fcf189048c860e9e058f025b8c4826a4305c7030b866542c6e16729890ce5047481212187fc82ffc0f060791033c8638274431e57031d83fcc0b963a410e3484cfa684307911500490862bf2180e9c10c57e438d2136e9810c101417fe1b7f023981714084a1e0102f981e5c08ae040703838131c0ace0507030b812d40c5e04b713604bb060d1205890e3149b061f9e0ff905ff810640b1e3a4103508b5045e82294102a7868640e9e04750ded4bd060c02072d02d281e940dbe053f18a085c0c09bd2d418ef5860ac2bf2394190a08123a528312ef09704c50608ea114690a0c501c3a7d3e41826d84ee41fe604910aca4e90617fe298108258687c78830401029682ffc0ea2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xfff025f8137c0b7e073f02fb81efc72c92d658f008115c7e4a06569cb2cf0940cea058f07fc82ffc08323a65035f8eb2274cb0bff1e32818dc0f6a3c009e32c12dc0eae1aac9a32c17d44449246582978e196794a058f031783f3c434a1731026b81d5c45e206b71cd289694080a19bb0f6a8e8124b4b348502024e6960eee07af022f88892434b0be90202818640bae1dd3025783fbc08ee0bd715124f2960c6a06b707fc82ffc0832058f13924c2960c8e05471f92c1c1c0d0e06171fa849c960c5e0401029683ffc424a0ff1020481b5c0b6e076f0277811d464492125826b81d5c089e26249b12c185c58e1262587e7812dc544b222511784c896420a056e9112c173c784b078f07fc810147e0a3145031a8153c08ea2ac5026c81114478a0fd90397817cc798923c587fc81014758a072f02ec8fb140f8a22011b62854da7d8b068f19388ab226d8b19870dc38cea2758b22c502024ab16080a28c51162c17cc59893cc597bc84c1a598b0405031c8c4147a0a04049462c1cbc4e8a077103e481d3c528a369893a2c1f240e9e369903508f5442aea05db038583f2c38d229459c5c8123a628b04051b2281b14510a054e9b22c8914648a228502098ffa2648b1da703a7489160f920bff11428d61475921575026d8176c1fb60ff303858162c0a960fcb0345816d438d2109b1ed481c7a6b0b0bff02da87b54490a1faf0a9b87ebc450a19870dc3871a47bb23da9105048a16080a072f02f98c812690b06c51442492163c022e050a434a216080a07c50bd789c127e0b0ff905ff81dcc560927058202818943e2d2b05823981cbc0a5e32049e82c1f142182054f03278d8143d6529058e4c8123a620b17b71d0248416780a06ae9f02c1adc31b52e059e788115a6c0b10c11e788191a740b2ed903178c8160c1e044f177c4f0160862065305ff81e440f06342102b581dac09d60ff303058162c0a96063b05e5815ec0eb61c690a74815440d860fe1020182f543c960530977cc3fe417fe041902c78c76425d2054f03ab812dc1ff228790222819140a0a108713bc8bde678522a39034f49de617fe0fcf024781e0c0f222979037481aa4565221411c084a5e608020bff02b5813ac1fe6058b02258152c0c76075b1eec815440d86064105ea8eca40ac12879824783fe417fe1d07151c83f3c7b7207050e3481e0c0f222a289edcc14b417fe38b918408f7640a9606cb07f98162c0b5604db033d81cec29d21e790a3081eb40d86051d0201868d271730bff03c181e4442822d3915948b1440d52054b036583fcc0b16073b11284b4e61ff2048502c2853a45622057b027d8182c0916076b033581aa445212a3987fc814b40ca63c29027e81bf40d5a07911ff085e64090a06e9092481dac1fe6060b02a58102c179638209eecc13440ea2134105f083f840e2216e098ecc1d5c1f9e04b714e44bb66653206a102878163c0e5e0ff905ff81dcc0c1e062f07fc814b417fe315902d6818dc17ee0bdf15e481afc0832) (ReplayFast.packedGroup 4 0x163c085e050f117883fe417fe04190307818bc0eae0fcf1c5a812dc089e1d8514824e2d6096e054f1d6a83fe4080a0bff02978173c0f1e064f02278135c0d6e31e5123281dcc0cea07750387818646baa1ed5180a8c2940912199503838109c0e4e06671224866343da23fb103ae855d4095204db026381b1c1fe60407030381aec094e05a717884d756080a06c508608191c0a8e048f1d8a81c1c0d0e075d1b124eb560f1e04d7035b814bc085e044f117883fe4080a0bff03278bd94444a05cf0397819542bea30711b0281dcc0e1e18db030c83fec0a0e040703838131c08ce04570f00889541ff204d902ec89a5244ab04051c78855d409b606db02ed82f6c1fe6060b03858122c0e560beb035d8186c0ef605eb19288146408720489025c89a540c52052502718152408f20558934ac173c080a3605034781c3c7c0a061907fd8141c080e070702938119c0c8e0427022b8780448913b158297810bc59ca069503078135c0a1e044f03278b7940b9e3865117883fe417fe05f503c781adc0e5e07731a7881364331a30e5180a8ff940e1d30158202810945ac93fe582028186409721955186881c1c084e07270333891225bcb06a102e78879445e206b718f2cd1940e5d21e587fc82ffc1ffe077305e781adc1ff23c251a78811142e6d2ce583078135c089e050f0c828dd9261cb040503e28c29421812f6583278d1926ecb))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| pos 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| pos 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| pos 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 44, 79, 90, 152, 169, 174, 181, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| pos 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h44, h79, h90, h152, h169, h174, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b76 b84 b87 b90 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
