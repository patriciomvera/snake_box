import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,true,true),(7,false,false),(44,true,false),(31,false,true),(31,true,true),(55,true,true),(38,true,false),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(7,false,false),(44,true,false),(31,false,true),(31,true,true),(55,true,true),(38,true,false),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 77524764762243) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110511187370119))) (.fork (leaf 110511187370117) (.fork (leaf 118480929112868742923075716) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 44531361882121) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801187861) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768329) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550627475) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894341157)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))) (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723149) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 130304812884109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 65424633159703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132727140421))) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635))) (.fork (leaf 15504007363) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100659037338227769512) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528305946681))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4309291) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243789))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (.fork (leaf 1138795) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1204259) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14362001427))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10939990040) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 95669054717996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1532019) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 97))) (.fork (leaf 13087367299) (.fork (leaf 11545476112387) (leaf 78582687194285503361908741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 79187223900077411688054791) (leaf 40134926082057)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 8247209713667) (.fork (leaf 85221614641283) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 44531361898509) (.fork (leaf 116008879808643) (leaf 46732801155093))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 48929945346069) (leaf 84122774184073)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 1335331) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 1450033))))) (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 134702859460757) (leaf 1499191)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 35737953558553) (leaf 136902151184567))) (.fork (leaf 1531963) (.fork (leaf 35738221912093) (leaf 8657575999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 12953575609)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 124808731320451) (leaf 46734412161093))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1630279))))) (.fork (.fork (.fork (leaf 128107132035209) (.fork (leaf 100344237589254090412032012) (leaf 130306155323589))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 135804116164759) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584173080))) (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 136904298930391)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 15772475619) (leaf 64328209031205))) (.fork (leaf 61029942616163) (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 62129856913489) (leaf 62129722695761))) (.fork (leaf 70926084153425) (.fork (leaf 1990771) (leaf 112434676557187077582389332)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 136905641205973)) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775308983) (leaf 136905775456441))) (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825339096) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 139105067180221) (leaf 69827243663423))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4227333)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4292877) (leaf 4210967))) (.fork (leaf 4260121) (.fork (leaf 4292907) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4227413)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4260183) (leaf 4292957))) (.fork (leaf 4227453) (.fork (leaf 4424073) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4489643))) (.fork (leaf 4456913) (.fork (leaf 4489695) (leaf 4456953)))) (.fork (.fork (leaf 4522493) (.fork (leaf 1138723) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 13422911560))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 1794187)) (.fork (leaf 16643981323) (.fork (leaf 136349106503696) (leaf 1335315)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 1532051) (.fork (leaf 13422977096) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 1597475)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 136351119769646))) (.fork (leaf 136351656640566) (.fork (leaf 13423304776) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 1794115) (leaf 15033983072))) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 15772319828) (leaf 136353669906516))) (.fork (leaf 136353804124246) (.fork (leaf 1794163) (leaf 16644792440)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 136354475212896) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1bec0bed01f6877b037b40bdb0cf604f6807b43dd81ddb81bb06bb415da02ec1ced833b013b431da08ec00ede1f6c0f6d03b686db02db6036c1d6d06b6815b065b704b600b6879b41cd80cdb0d360536809b438d818dbe046c086d003687eb03eb607ac1bad05d680eb076b706d602d6866b41358035b0f56075681ab43558155bc0558395a0cad02560456c01583e5a0f2d03960d96e0b2c032d0e96834b014b6192c092d0096878b038b7e062c1a2d0516808b070b4185b02160416800b43f981f9b81f306f34179a03cc1dcd837301734339a09cc01cde1ecc0ecd036686b302b3602cc1ccd066681330233700660fa683d340e98369b05a601a6875341a980a9be194c094d00a6879303936064c1a4d0526809307137062602268213400983f1b07c603c686e341718071bc3b181b1a058d0cc604c6c03183d1a0e8d03460d46e0a8c028d0e46832301236088c008d0f8683c301c37f0d86058680c343a181a1a050d864302434021a1e0c0e0dc0c18341a0a0d01060e06c1818081a080d00060ffaf07fa03fa86fd417e807eb0efa06fa817d433e813eb807d07bd41dea06f41af582bd00bd439ea0cf404f5f0c7a047a803d43ee81eeb03ba0dba82dd406e83aeb835d015d432ea09740175879d039d40cea1a740a75e02741c75063a811d021d600741fb507da81ed06ed705da01da876d41b680b6b0cda04da806d43d681d6bf035a0d5a82ad40568396a0cb5812d022d4016a1f340f35c0e68366a0b35019a0e9ac1a680a6a1935049a009af0f1a071a818d43468146b011a0e1a830d40868106b800d07f541faa07d41bd582f500f543baa0dd405d5f0cea04ea807543da81dab036a0d6a82b5405a839ab83350135431aa08d400d587d503d540eaa1b540b55e03541d5506aa815506556095401550f2a8395019570d2a052a8095438a818ab022a042a801543f281f2bfc0f28372a0b9501ca0eca836560594199504ca806507a57074a034a86a541528052b0e4a064a812541128012bc3e281e2a07150d8a058ac06283a2a0d15028a0c8ae091401150f0a8385018561a140a15010a870503057c0828102a00150ff207f2c0fc837ca0be501f20ef2e0de405e50cf28279007961ee40ee5037286b902b9780b90739419ca04e418e58239003943eca0f640765c36c816ca03650eb206b2c0ac832ca096500b20f32fc1cc80cca1a6505320132871960c6404650432801907e9707d203d286e941748074b0ed206d2816943348134bc03483d4a0ea503520d52c1548054a1ca506520252e08a400a50f9283c901c961b240b250192874903497c0a48324a092500920f12c1c480c4a1a2505120112e1c240c2502128209000961fc40fc503e286f102f1780f1077141b8a05c419c58271007143d8a0ec406c5c3588158a02c50e620662c0988118a00c50fa207a2fe07441b4505a280d1075141a8b02a20ca28251402883c8b839101914348a0a440245871103114088a08440045e1f840f8503c286e102e1603841d8506c281610661704c200c287a141d080d0b0d42054280a143908190be04840885004287c103c1607041b05058280c10741706820282864141208020b0f020702818143408140bc0408380a0c0502020402c00083ff20ff903fc0dfce0bf803f90efc837e017e619f809f900fc87be03be7e06f81af9057c80be073e60cf804f90c7c823e003e70fbc07bc81de436f016f301bc0ebc835e40af032f3c12f002f21e79073c033cc34f014f202790e3c063ce04780879003c87ee03ee607b81bb905dc80ee076e7c1b700b7219b904dc00dcc3d701d7206b90d5c055ce02b81cb9065c812e022e600b81f39079c81ce06ce782ce00ce43a720d380539864e024e402721e380e39c0c7034720a39011c0e1cc187008720839001c0fecff83f601f6437b20bd803d90eecc1bb00bb219d904ec00ece1ed80ed9036c86b602b6602d81cd9066c8136063678236003643eb20f58075986d602d6406b21d580d59c0ab032b2095900ac0f2cc1cb00cb21a59052c012cf87160316408b20858005987e603e640f321b980b99c07303b320d9902cc0cccc133003321e99074c034cf0d4c054c80a6439301933024c044c802643e301e3381c606c64163203181d19834601464323209180119f8786038640c321a180a19010cc383018320419040c000ce1fe80fe903f486fa02fa603e81de906f4817a067a7827a007a43dd20ee806e986ba02ba405d21ce80ce9c09d031d208e900740fb4c1ed00ed21b6905b401b4f875a035a40ad219680969805a079a41cd206681a69c14d004d21c6906340234c10d000d21fa907d403d4f0dd405d480ea43b501b5302d40cd4826a403503d5383aa01aa435520aa802a9872a032a4095208a800a9fc3e501e5207290d94059480ca61d280d290294864a024a700940f14838a40c50345305140114870a418500853c105000521fc907e403e4c3790179203c90ee406e4e05c819c904e4807207b260ec806c90d6482b200b27c3990199204c904640064c3e901e9207490da405a4e03481d4906a4815206526094801490f2483920192786920292404921c480c4981120212400921f880f89c0f1037120b8901c40ec4c1b100b12198904c400c4fc3d101d1206890d44054480a261c880c8902448222002270f84078481c243610161301840e84834240a103213c121002121e0907040304c3410141202090e040604e04080809000487fc03fc607f01bf105f880fc077c7c1be00be219f104f800f8c3de01de206f10d780578e02f01cf10678813c063c608f000f10fb883dc01dc786dc02dc406e21d700d71815c065c412e201701e71c1ce00ce21a7105380138c38e018e2047104380038ff0fd807d881ec43760176203b1876c036c40b6219b009b1c03603d620eb103580d58c156005621cb106580258f0458005887cc41e600e630d98059880cc43a601a63814c064c4126201301e31838c018c434620a300231f0e180618810c4106000630fe807e881f4437a017a380f4077441ba205d019d18274007443da20ed006d1e1ad00ad1016887340334604d008d1006887d403d4703a80da882d4406a03aa306a802a88654412a002a3f0f2807288194434a014a2025187140314408a208500051c3f201f2207910dc805c8c07203b220d9102c80cc8f04c800c887a441d200d230d48054880a443920192381240224401221f100f1181c406c44162203101d11f0688028886444122002230f0807088184434201423808407044182204100811800407f841fc207e01be1e0be003e10ef083780178619e009e100f087b803b8703700d7082b8405c039c3067002708638411c001c3f87d803d840ec21b600b6101b0c3ac01ac205610cb004b0e01601e6107308198069860a6002610e308318011878218001843f420fa007a186e802e8407421da00da1c0b40334209a100d00f50c1d400d421aa105500150f872803284094208a000a187c803c840e421b200b21c06403a420d2102900c90c124002421e2107100310f0d100510808843840184302100410800843f801f8381f006f04178203c01dc1837001704338209c001c1f87b003b040d821ac00ac180b007304198204c008c1c01803e820f4103a00da0c168006821d4106a002a0f0ca004a0805043c801c8303200d208290404803883831001104108200401f8183e001e0437020b800381f0ec006c0816043300130300c00f4083a040d00350382a000a0439020c8004818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fb0bfd882427c531e711b144b8a6154608e29b14c25c415452629840082bb43eaa0b21068e828243c5616330b39490a62e820b989c14c5cc4166208c29814c200412421721061c4bf263c420a389be4c5a942c06088304d585eac2c66173305b98312c73620ce49ce4c278c2c161e0b0b1985ccc13560aeb1fe849b2613c60a930be28cb2619c61f990f35858cc2c1534c985248585458c2165a9464c350c3c2530c9855a879d2419309e305b9833cc2c6608b304d5879ac2dd6088306718580c15261e1292a4ce24419c539499b0085852529308cb04598282c17313e498fac820925c93096506548e6c42ee609330f5982c2c2ca221009624c7c24154a0a650fc4835241325304985018ee243cd616330685828642c713b8985768278c11c60ce30f6e8248c2c720d0b0585858cc126629090475892c25d1309e30519834cc2c660b330f358a42419d63cb09644c58cc146534899fd88302249130aed15848237411c61e6b0bb5858cc11660b7306b988c22561321b11bd888c2673620a089e84c784c12460b529a84c7f2419c9250984c0831c43f1129098576826ac3cd60883046e8238a6c130aed04f18e024110608dd06018238c58131e130f35890262c661f6a9c04c278c13560bab0b1982ccc3ed60d6b0f098248c11c52bf18be4878e267e309810b38878c43f112df184f1828cc1a6616330599826ac3cd60ceb04418dbc611c616530f094ebc63c2608b30b754cbc62d4a16031c784f3c615da303104f14d3c61686174306584e3c615da1e39068582c2c2c66093304d5879ac1256088319b8c338c46e31e9d068e4f5c615da09e30f4e8790c3c2629718b528580c11061e3904d5858cc1a15267185768278c16e61f730679858cc166608b304d5879ac1a5616eb1c18481c61ab21f989fd8ce2c4140637b184f1859cc3ce60d730b1982ccc11661f6b05d585dac456139b18f8485aa419521f8890d8c278c16e60cf30b19822cc13561e6b0b7588ac611063cb184718338c124624b184498784a71630aed0b398b24415da0d731be8822cc3d3a176b06714acc63e1209e304a48352419ca16a50f098790c72c1293184008258419c209809f18c2bb413c60a33069987ccc2c660b330459826ac3cd60ceb0b958e0c619c60d1d1818c7a743c863fd184418580c3c2537d185768278c2ce61e7306b9858cc166608b30f1587dac1756176b068e8220c19c616031b68c790c3c2526d18f8482bb42ce61e6b05048338c2d520b430fc4834743ee630d18599834aa41a316330599878ac3ed60bab16904ed462dda095d10284cd4610020c6105b0826025aa309a9067a87b841412163518a8c25cc2e661f4a9f28c30042dda08550fca83104153a0da105d087cd417ba0ab90b5c85ee418b12851868e82d0c19c5205185ae8314a7f230be90ef482c926f23080106998202c57233c2104c04ce4619ea1ee11f888cc442c6935918f5c82ee43d2d39918599835aa53230cf510c84c6463c560d1c90c8cbd046d822dc11b48c26cc3f6616330459878ac3ed61fab16904b2461a3a16330f1549246110638919a70835aa51231723068e4c24612860ce29048c2ad412e93f1184d487b8419ea1ed09388c33bc114616be9588c8c443ce533118ba588c4616660bb29e88c20345a23291104b54d4462c661e6a9288c79ac722316330b454a446126609ca9888c378c2e062ca09f08c57f418a52e1185998d84610160d989308c206c10b53a118b7685f7417ba1ed29108c82042e120a790f7c87ec248230de30b2d82d6c3bd61e1b063d85e1c154e16150676823b4155a2e6091f0c22242e5236610b0a82ab43cf60ced0f0d8291a43c30bab059985d2a5dc316330599878ac17562ae1868e87df43d0522e185cc8f3863d062ce184058d38616660baa9270cfa04149138e184448378c12b6167b04238229c70c20a49047685ca42cda1615042985c4a5ac32c21051d4d5861036167b0b0a4e5862efa099294b0c28d462c30d990465822cc14152e618b6985c4a6cc3088906f1859b42e5217130b0a85c9c58c31deb063d4d186103608469230c59b42e25386184238229c6c020cec9030c5bb4128e0927054e89e8615c617dd0f714ae8610021f0904c087e2412420aa90f68496862f8a09929cd0cae043c2529a1869582ccc19d521a184448378c2cb608db0b938d48275430a151b0085db4454317271e50c77ac2f0d2ca186c982ff269430aed04f1828cc6e4236c09850c2bb413c60b7317a08dc862c660c7d053e8ac02564316ed042e879743dc53d218b52828e25a432b811a104d486149217131c90c2bc410ca1f289890c200468021f089f10c2ccc1a652e21840085984530126218fcc8256417312a218400832043c2e34209e10c30641b312c218bf587e1a68430aed04f18ff0414fa33c113c08784a7f830aed04f18320c2d060c7d15e0c2f4c3c2533c185768278c14fa2e4096e0c20043e1228c104c0821442cc21ed1152087aa43f1136c185768278c14660d330f99858cc166608b304d5833ac2e5639409460c7c243ec22241152087e225e830aed04f182dcc3ee60cf30b1982ccc116609ab069585bac72832b810f0982f4c4f0216831720c280c1a3936418444836a417520a489520c2aa418a21ed09120c7aa4122209d09620c5e6c10b61deb040d85c9c108e20419b00823b27f031f0904f182e243c25278185e985df43d052b8186e98580c2d052381858485c243de2358186d8831024b031f610f4a858d253031f6104c04c6062c660dca90c0c24cc1b553e818ef58596a5d030d1d1b40c26042e5608b30f994aa062c661e6b047148a0615920cec9e40c77ac103615eb042d831043de20b089840c7df41a392081860087fac10b60c410b7882c2276031deb0af54ac0613560c829980c31143d7a0b989e80c30043fd6085b058485c242de2310184d88310242031eb9061c4f8062d4a1603049c4d80660020de29300c30043fd6173b065d8310414f209b10b7c4d00613021f89069982ccc3ee530018fe9820cc2e25) (ReplayFast.packedGroup 6 0x1fab10ea4a8d6156a0b74991ac58cc16e522358f568e0d2786b080b118882742686b3e210675490d673520b729c1ac25b43ed9283586f1857ac3fd61deb040d85a9c114e39b89deac32b41ada33d58afa8213247ab170304e485a443de935d5946a8e1824bab16bd068e4e75618820be90efc4c7564caa1e3e90eac9b543d053ed5840d8229a5dab17270b894db561a660980936ac278c1ba62bc0956ac58cc13d532d586388260245ab0ae30582827e259ab163518a88582249ab173304b94e35615a6096c946ac206c2df530d58470879844c722e8904c04dd5618da171293aac378c3dc616e305c98234c2e253d5585998b5561ad608e29aaac300417d608bb062085b04158216f89f2ac2d0c1a392e558f5685c4a6cab0dab0f414995611ea16569d2ac7c243d520aa90fc44895613c6089304a187a0c1bbe0cf50f2b4a1562f361deb055d4815658820b089fcac200415da09e30685878ac1a3a33c10f3e8bf243c712d9585768278c18fa0a7d04414a6562dd20b9898cac5d0c3dd239189f4acc6043cd52e958b198da562fe60d98934acbb941352096506548979413ce2494964ac33b445421712924ac2bb473620b730bb987dcc11e60cf30b19824cc16661733045985fcc13561e6b0f5982c2c1a561e0b0b758238c19c6261504f68f3c24c2b080105768278c5fca0c7d04498784c12461603068e87c044c4216510f1c4ff9614da0a4897f2c220c18be33c093f2c22241bc60da505d2829242e260b5b0f0d82a9a4bcb08010576821a418d209670b808b9225dcb080105768f3943c02170105f6820744f713ce585768278c4f4a22651cb28b69414fa1e7d04f685fb411062a8504d582eac2c660b330f39828242c121e311dfc4e59610021f09060882844142e160106808a7644f720a0312488ee2244cb08010f8482bb413c60c7d16d2830441422160106808a764609227b893d2c200415da09010f80877b43fda2cb896d2c20047f620a090b048d4943c6229d915428280c5d120981069082c842c423d29049188c94614a163306858dc942c7130a584f1879ac19c6089319ec4dc9613c6160b0fb587e64664b0afd0f0948c9611060bab05998de426a4b080104f18c914758a202514dc8df243c2625f90f218eae41282174110028582c3c561f9919e0833641106302590c08242a404b08010f8482bb44d9220c91b048b7c473921f89172c87e6414e2167104c0879643e82299915d483474110639a90f154eb1613c622691fa287a4c1ab220710b05858cc13161e6b0412825e419c53f458f8482bb413c629b91422858cc16e6160b0685878ac13d61f890fcc8347467820aa50be4820a415fa09390f0987b7416a532459f8289e14537228450b198efe42efa32849422c278c2f161e6b06728338c2d4a24b093c2c200415da09e30f498ca142c66086b0f358338c12f21e9d04618aea42e622a8517448ee24750b162104c04aa1665f226389942c7c2415da09e305b987dac77f21f890f0987bb42f9232f09f82c20043e120aed1e02883243f120c710be4829c42ce229711b02858cc14663bf904c087bb43e8234589b02c278c3cd6290904718338c152622989e02c278c537237c90f09897e43c863bf91002c58cc2f162909067282a9468d13bf98f8482dcc1a161e2b0fc48cf04154a2bf092fcc338c3cd6096b06b5858cc12660b3305b987bac10962c4906724cbe610020aed04f185c043e022d79063e829f43fc6088304d582eac2c660b330535879cc1ad60a091f148238a5af308010576834747f621e2b0495828242c6609330690825c43ce216210f3582c2c2cd63e0117144d1e613c60ce30f35825ac2c6609330fb587bac13261e1293dcc5a3c59713bb98f9d822ec3bd617eb0b2d85c9c14f636411ca44e6e618a6171294dcc7c243ed616eb0b19822cc2f160cf31dec4eae613c6094305498350c50720cb0965cc20043e120aed04f18d8e415020c1105088285c15120d1d1fd88cbc43c560d2b0b04858cc166608730f35833ac19c61e1304a18350c19613639862f898e610020aed04f18260414663e310b19831f414fa09ab04414a0e63e1208730639858cc12660b730fc58ef663f120aa506724cf662ce6086b0b04834c4126208c292ecc20046942098094ecc2bb43dda09ed0af6877b417da26a91c58828242c123099040087c241a0209710f388b964129235590671879ac12d60d6b0b19824cc16661f6b0f758212c5661355985768790c3d3a33191be488a6411c53e59863c832125cb308010680831c468d13a598af587fac3bd6081b0bc38229c40813459840087c2415da09e31c58828242c121e310ba08d1a42f920a710b388a6643d3a177d11348338c65e22c0894ccc82643c863319047188a642c06088305d58aa661666080b05cc48a6613c61e130551823ac1266166a9c4cc5ccc18160b98984cccda45631209984008338c7232176b0ba0822cc7f512b19900c8595a66331e6b06b5858cc16661f6b05d58f3c272330ce30fce825ac12661f2a9f0cc5bb42f2a1f2d1d5082db42f0e08470ef58206c2e0e16470b7d87934153a17dd069a4806610021f0904f1826a47dd217450fa2833942f16084b0b1982ccc14661e73040582604485216089f74c20043e1238b11f18828242c12098104a0878c468d217c90668826cc17661fb30b1982ccc11661f6b06b587eac79e20ce299b4c20043e1208110608828442f121fa704d48334413660bb30b1982ccc3ed60d6b1eb88338a64d31fff04df489a615da1e9d047e8cb2268d31f09133887e2270d31f750fbe8c1a62c6a21e10f414fea61ae6160897d4c24cc159537a98439879ac69e20ce295d4c278c2c0633c11ed4ca6843c252da98685878ac67821e389cd4c58cc135529a98f3585dac2c6608b305b9835cc515126a9840087c242d020bd10be882e241b6e08771a44492a6436237b11454ce6c42c1130a9840087d04168216091588827424e530aed05ce8267419c623299c4887a0a7a5308e306ee879ac2c6608aa9c94c77ac2fd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c70b9d8fcf24247080105768278c5786098306c18785c10ee08d7051f823fc16c60cf50f3582dac2c661733051987d2c13022e210baa828d257870de3133e85c4c777217270f938229c3bd617eb040d85e6c2f8e16bb051385cec7e7a0c791dfe8a30c5b2a177f0af782eac73223d3c9461c830c13ce2f829061c20043e120bd10be887f4417120bd70b8b832dc126e08b70beb87e143e860cf504518f4f43cd6096b06b582dac2c660933059985ccc2d161e2b0fb582a2c17561f4b0b0287de42d32337497c1c7c2415da09e31e818587c18ae17af05ef8377c3ede1f850fa18f4f43cd6096b06b5858cc12660b3305b987dac1516164b04e587bac10961f891d2a87cc41b8a0ce5047c832943c26092d04c9820341b3a0cfd06ca4f40e10021fff18018265c12ae0d970fc28228c7a7a1e6b0b19828cc2d160dcb0b15826042ee217550b46821b4194a16190f024c00e19ea2dfd0637829bc135e353d1e9e4eff62dda0cf1064287c14127a086296fec7e1441fa171f043f89bf47a7a08e305778788c19e20c84937ec79ac1ad60b6b0b1982ccc2e660a330f1587dac17561f4b17108cdd241fb08010fa18338c3cd60d6b05b58d4f42c660b330b9987c7c6afb0a3305b982ecc3e96317d84c08b88474aa2e7d851a824843da1267d8b768378c10860a43048b831dc2ffe0cff0b1f825fc19ae0cf51a9e8f4f42fde0cf1064282aec3bd6179b0f04826c4667a0d6e9adec20043e120aed0fd4829a43dae090f05078263c3f0a1f430671879ac12d61633049982dcc15161f890f9887de2617b1e6b1068835aa7e7b09b10f04833c414f226011f0e827e2667b1f850fa18338a7a7b0b8504518238a6a7b1e6b05b5858cc2e660a330f1587d2c5c4237349b1ec588c40c1263d8f458f63412661e3317f6488f6119a25349e1ec23b42c2a343d85238786c3cf5383d849485852507b16ed045a8bf7410ba0a9c97eec5bb4166a1fdd045a4ef7651ba0c0095eec2dac19c533dd86ef82d3417bd3ddd8444857ac3fd61deb040d85e6c2f0e095b0b848a13419d936dd86ae877f24dbb170913088e18255bb0c010fe685c24161208ed06e0857c42f1a0b34946ec2b04138209d8906ec957413c53f5d84448378c3fd63a59040d831b412b608a71c308b9541491355d986a820024abb0d990bf98202c1816285d0b1982ccc2e6616a50f1587dac17560b6b0f098338c3c86089319e08220a50bb17f304058302c2c660b330b998582c1a161e2b0fb582eac16d61f99051c8338c79e233c094cec200415c2354c90cec238c3cd616330b8585a2c3f720c04954ec200415da1e15048a82e7c13c2234c924ec300411123a4d0620826c46e1a17090bcd87e6c3bd617eb0b2d82cec11761fc70524829e413f20cad0f5685be47c3b0be904114b87615da09e304c18360c17de17d30f5e831143e4a08190bb1894447c99281d8f848278c2e8a17d306724bfb610020a610bb08260277db28f5167a4afb64b5a3a5499f6c29e42df123ed844885bf463da1f69146682e6411ca3ce098f6c200476da09d1047287a0c1356236d05d54abb62f36085b052d877ac10361e1b0b2385c9c108e0b271d06483b610021f09051982dcc4edb353504c04edb6100209b305d988db62c660b3305198202c7e19256d84d982ecc3f6616330599822cc3c561f6b040587eac4daa16e11136c2bb459ea0b99109a85a0c1b32286d86ce8c1b615ba0d1c9036c33ec2df61efb0ef58206c143616470b938211c1a4e3a0c96d6c29c4114a080492d6c2dcc3ee61633059985fcc1a562cf505cc4dab63ca21e4906684eab610021f0911208792413021e710bf84d2b619d626d49256c7c24196609b30bc58334419ca0b4906484dcb63c66093305f94ecb63ca20cd09596c2bb414660d330f99858cc166608b30bf9826ac19d6172b05cc89b546c5b0d1d06ce87a0a745b080105768ef3413a20b1104c08d0b614660d330f99858cc166608b304d5833ac2e5626d515704ef3615da09b3109a858cc3efa319096e6c200415da09e3050e831f414fa0c8304d582eac3f5616330599822cc1466080b0fd98b33613020b9906a082742719b0a7d06414a3363ed20d111e1a82e627e9b16ed0b0d8c1343c360bbd06de8351c1539234d84de833d462c208349aa6c35841301254d8400828cc431a082104c04853616e61f889f26c2bb413c60d830bc183012749b08890af587fac3bd6081b0bcd8256c70c217091426c2b241491304d8af587fac74b21deb040d8789c114e27551c304ce362d2e17b90f4b4f6362d161e8b0b19824cc2fe6092b167a83662431b170b0b4587ee41009368d8400824ac1656172b049985ccc11661e8b044587ccc5119388d940682002511b09810fdc879c410093f0d84c0858641b31370d84448e18419da081b0bc387e1c2e761deb0bf5829e42cb61f5b1aaa829242f6209c89706c5c841301360d8b048935418153a0d8b7685f3419da08ed13aa8b0361b7a0bbd054e490363d860a9c9c06c8bd42cad280d85198fe541301200d85b987dcc2c660b330bf9834cc67e92bf586058cfd65dea0d9891fac20043e120aed0500835041a320cd104ee87b741452168c977ac200415da0a191e1083474532a0980917ac33d413bd3cf5847e8347259eb0aed045e8975249eb08b31c7ac5cac1a3928f5845985caa61eb1f6904c0483d615da09e3063e829f4150527758b4a858d276eb17310b4a8b35266eb0aed119a89b542c6a0a350f418267466692975860589354141121758400858d4146a37350b4a85d546d012a758f8482bb414660b730f1587dac3f1226d51ada82ecc3f6621350599822cc2e961fab0b1a828d42d063db584ce833741a3935b5840087c247e2209d10fc885f2413020b4104a0858d462a21ff0955ac7c2413c630a10fc48a90413661fb3109a858cc11660afd0fb587eac734137358576858d4146a0a95199ac2d541a392335857682af43e7a0d1c9a9ac7e443f112535845b8779c2e5e21910f2b484d613661fb30b19822cc3ed6) (ReplayFast.packedGroup 6 0xb6b138d4a6ee752624cb0f4c85fcc10161633059985a2c3c560bab17258581279770ce305b585ccc181634ca9c5dc932c3d3236730bf9890247f012f3b84008278c63b60a81050b880ec1b721e990bf98202c18161633059985ccc3c561f6b05d582dac19c608e317258a14a64770aed0fb5833ac2c660b330f35834ac19c633b30471480ee13c624cb06dc87a642fe60c0b0b1985ccc2e161e2b0fb582dac10f229731d498784a63b736db06dc87a6459c22d949b6dcc7ac4fd60c5f04f189d6c73620b730fb9833cc4e1616330599822cc75261e6b069585bac4e35275b840087c2415da09e30fff8aa6c19c61e6b04b5835ac2ed61633049982ccc11660a3305b987bcc2e161e2b0fb582a2c109616cb05d5835cc10f23a9305bc8f24c3c260d65053283714166224f30fc48260418e20a0919a88a4c414421fc10b148354c7a5208830b418c20415e92a9b84f18350c2e863b1b043c85c2c3e16088b0b1982ccc2e661e6b067582cac4e3729730f094ec6e3e120aed04f18e06c11c61e6b0bb5858cc11660b730f1587dac13d60d73068e8784c1806200b05328371412f20b530fc4820a41011381b85768bfac12460d1d1e65878aa5fd73beb04f14dfae7942165a93f5cafac69953beb91658784a57d709e30bf98302c2c6617330fb582dac19c63e0b04714c7ae15da09e319258932c46d61fed06dc87a642fe6080b0605858cc1666173305b985aac3ed6084b05d582dac73620ce3047182c8c51661e1291b5c9cac19c61e6b04b5835ac2ed61633049982ccc11660a3305b985a2c3c561f6b155985bcc3e5616cb05d5835cc73623fab053287f1458a53fab840087c2415da09e3175587c8c16460d1d0f0985df43f3a2a731a3c879941a9216090f20895325d57080104f187ffc433a16050f32832943ce21e1304c0878c465961609069685a4c66a22931057a87a0a4e57080104f18e0ac11c6219d0f35825ac2ed60a6504b2832942c6609330459828cc2d161f6b155985bcc1ae616050f09879c4192632cb04c04e0ae3e120aed04f187c8c1646320b1cd888b2c3c260a9306498790c1a3a1e2b0495858cc12661673057985fcc3d162dad0fc48cb2c6d1a1e650f4c4cb2e4c1608009165c7dac799716330bf98d32e1b721e989265c2bb413c6348b06dc87a642fe6080b0605858cc166617330f1587dac17560b6b1aa5c338c11c62e4b0f098c52e2ca6092311b88220a5c970aed04f18224c3c8632e304414c92e15da09e30fdc85c2c3e16088b0b1982ccc2e66178b04d5879ac3ee60ceb05958338c11c639b117458784c1646165304918d22c1a3a1e9d06dc8220a5d170aed04f182a4c11261e431c458d22c1a3a0db914844d22e2ede164505d74e22e17f20db906724c22e2d9a1ecd06ef4fc2e1bc6172706d38eb4a4e1709e305b987dcc19e616330599822cc3cd61f0b0b758338c11c608791f05c350c50a52e0b9fae829b474b1260b8f1887d242c8216089905c2bb413c61f73067982ccc11660d2b0b758c02e6da20d1c9005c20043e120aed0471879ac12d6176b0b19824cc11660a3305b9878ac11560a8b06b982de41af21743049882cc41a3a1f8904c08300c18e20ddd05108282249e708010f8482bb413c609530f298248c19ca0d1d06e285d0c3f123c9305988260418e20a090fe0858a252e70aed06718238c2e860923068e4d9ce194a0b2315408b14a54e708010f848790c2efa0ce31c8c8d1e412d627290f5a824b41a92093314d48592c52621e4104ca4cece2e8623b38f91834727b671ead06294b6ce164608e29ad9cb8cc5866080e9cd9c278c13561e6b06718238c2c861653062982df411052ab38f8482dcc2d162dad0fc44b2ce1bc6167b04538bd4c2c2928b385498224c19ca08830f928780a6e671713043285852766709e305b9833cc2c6608b304d5879ac2dd636f10b414a4ce6ea609e29899c32e42e72163d06814b8ce2e4a09a516298583a746708891208829242f4a23e11e1e4b0ce13c60d0b0fb58d44a706716fd1fe94a0ce3ed630339cd485a0a406717dd054e4ff4e3d0630250bac4df4e3e121e6b14d4858cc1262214c91e9c278c16e60cf30b19822cc3cd616eb06718238c12862ad29769c339411c609530f524eb4e3da617129569c348c3c2532d386f185e6c10b61deb040d8236c2e4e167b0f94858542cda2f53849285c4a6ea709ab0f3587a0c11260ce299a9c26ac3d05235384538f54e5caa386096a9c7b242c29355384f185fcc10160c0b0b1982ccc2e661f6b05d582dac2d062a538f418338c11c6165312584b14e13c6168b0fb58301450a70b230f094c14e11120de30f64834946f2737550fb649e4e2c6216b1050787e144525239386008378c139a3f5d062082ac42e1226dd0bcd8b1043d5a1deb06368bb5275270d4311898d24c19c522938fa18f24e19c61f791a49c25ac4927093305454e24e18020da10b5082ae2412709e306718998c1ad61e831d89c2ccc3d26084b067248c4e3f0a0d4305e282de26a271e130b018f48272270c01058485c2411e231009f09c22241bc60929043282c242f36085b0ef58206c2e4e08471209c5c4c702708ad0fb64a04e13c61613050b836dc5b2a167f05d58cd8c16661f610b4a85d2c2c692de39b7185a0c3d062b811171879ac2c661e2b0fb58d0826dc70bab133182ccc1a462d549971c23741a3922e385768278c11c60ce30b298237444aa1e9d17314838e10021e6b06b582dac2c660b330b998d5f266c7080104d582eac3f5616330599822cc14660b730ba587ecc62f92e638f098a6841a39266384f1826ac17561633059987dac1ad630910f094918e5b460c009c31c78843da128639d2a87b4260c70aed051987ccc2c6608b306a5826ac2e561fd50f41826741a392da38f938229c2fd6081b066d87fac18823ea38478825443e5136a385768d4f411c60ce30b9182d0c1a3a1e2b0b95858cc11660d4b0f998b88442e93f239b91836e44245372386f18259c3c9e35bd0b898eee42e4e08a70ef58206c2f36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce31c4889e02675f0aed0fb5833ac2c660b3304d5879ac1a5633710f41486be49620b629f57c2bb413c61eed0bbe87a7419aa1e13069182d8a795f0c010b7685c242f361f9b042d877ac2fd6081b0af58591c12360dbb0b3d83104153a16151fc882f026a5f17d306228b8ba725f0aed0b1a8f6d41469212f868e8300c3c252e2f960787d84445e163305b98e954485d222f86a5826ac52662581131b490be15da09e30f158973c2c6a174b0fa582ccc2e660bab05b585a0c11c60ce30b2982374580d25cf840082bb44e520b41068e8274417661fb30599822cc2e961fab051a833742d052ccf840087c2415da09e304d487b845c1e33630f4185a0c671e2c4f0b19828cc17161e2b0fb58a9d413020c891927826744c520d1d051a8300c2e961e130f528ec4a649f080119c8858845aa12c4f840087c241366167306a58e23c3da209d10b04828d4185209210f248c482671f0aed1747858d4146a099d066e898a45a1e3a2d0b198292c17292e8f86a585d2c3e961633059985ccc14662a7505d9825cc755a09d09c47c7c24196609b30b3985e2c1a9609d10b04833942c6a0b590f2485ed419212d0f840082bb414661e2b04c0834743ce2099d16a84b83e6152163506a585d2c2c660b33153a82ecc44812c0f85768278c41c63363067187a0c2d0608930f4e8a35a6fef0aed0fb5833ac2c660b3304d5834ac55c12df78b818dbdc3ed925f7844485bb42e06166d05948b2cc18b231329b7bc7cb43de926f785c28238a75ef0cb90f9c87a841aa122f7860085bb42e060c41054e831e43f7a2f7706328226415092f778f8c87e8416720d3c9dbbc30042dda0b0d068682d7452ee09c90f60831d43ca9297786f185e4c144a0c229f3bc3474180616829b3bc78641a3926778f78825b274ef16ed103b8378a64ef08890f138bedc49c12c77860087fac10b60b090b84823c46b0120778fc18210c15c52fb784448249c164e081b0f0d8211c14b608ed069482c226b6f3f370f09496de18020ac10fd887cb41b2121b78444830ec14761deb0bf58596c3f360a7b05248e0f416112cb7914085c22696f0889046485b242e120ced1a308216a7e6f0cfd0f414bcde13c609ab05d5858cc16661f6b06b58784c19c608e306a18f8dc184a08cf1b1b8273a7c6f0baf05378d8de2e462c06931bca35c2d053a3785768278c13060d830fb185f4c465134378be98998c3d053837842285bda506f0c590f1d8271c62653fd78bf582faa5faf162305714df5e15da23d706718238c2e86289091ebce75c15d93dd78b3f83734107d35d785768a5cc73af0cbd0b9e8347263af3e17056b4875e61160dcd043f4bb5e100229a905048df4c166232d4996bc5fac3d4d22d78bca87cb43ce92cd78bc3833b269af0d23059185bba71af0d251ed94a35e15da09e31eab8784c3ed60ceb0b1982ccc3cd60d2b19718238a7aaf0aed04f18300c2ca60d1d162b8238a62af299d057482e627caf0ce904c04b95e6aba26949b2bc278c3c561f6b138d4a95e19c634930bbc4895e12461e129e2bc7e1411c52c579a88878aa68af1f0905e48d42270af0aed06b98dec4116608dd0bb58238a6f2f1fff06da85cb2772f0aed04f1859cc3ce60d730b1982ccc11661e2b05d585dac629608e29f4bcb1ec18be26969b4bcd834173126979cf38338c3cd6096b06b582dac2ed61633049982ccc2e6608b3051982dcc2e160a8b05d58302c1ae63d1706dc8b6527a2f38171d0b8f85c1b722117198085b843f4d211793138c29a7c2f08010f8482f442fa208089d0bc2d94582e3dfb0beb8591417ad2c17843c8e6c416f238269c0bccf9c1b7208011980858642dc208e10fd38260277cf08fd0fac4af9e3f720a0499f3c20043e120bd10be882024135217169cf3c20043e1209e306dc8e69c17a217d10fe8836dc40ce0bd70b2285f5c10321e1916338202412ca32670b19826ac3cd608e305918e59c3c26089317258220c125609330f558780a72cf0aed0475833ac12660b330f55834ac1a3a1e9d0f018220a64cf168b160382c8c14092c678b39835cc2c6608b3160385dac5b65206784f18350c5cf60d7905b2820242ce60d730b19822cc3c561f6b0bb589c6a734f0801146389a9c5b2a280705d583084553126a784008c09c704e262718538e6c43ee625ad05998308411c236d49853c20044e4e0c2106908a5d41731272784008e49c2c6617f31980823846aba09811b9683462724f08010519877cc13020d1904708f3926c4f3b0704004989e10020aed0f6e8ba24123208e304c082dac11c238989c13c7d9c2c8a17669813c20041a86174315dd8cc04184208e11ee38ba2413ce09809ee3c20043e120aed04f18347412560d2b0b95824cc166608b305f9833ac3e660d190f0982604575216a506088284471e128c78b0c87864500e2b470fa18350c2e862e7b1afd4ad1e588e096504d485aa419523e470b1985fcc660208e10fd38c4827c8f170b0b458b01c3f720b2304718281416d60bf11c4c4b11e10021f0905768278c5e0e081105088580415122187047187fe4164617f91603858cc2ce6178b0404833946f520a9317314861e15da09e30f35825ac1ad61633049982ccc3c562c0704858362c10960d1d05f18329419ca1e9d1f244bc1e1002350704718ec1e3cd60b6b0b1985ccc14660c0b19fd4d41e100209e30ffc82c8c2ff22c070b19859cc2f160a09067282384152609811a1a8784a580f0aed04f1878ac3ed6300a9403c2004142e2d9504d582eac2c660b3305198202c67f7098104708cc027bf7080119bd87c226bf708010f8482bb413c6323b0f0983294164608e30f35835ac2c660b330b4587b2c1b96162b0f15827ac10960d1d056e8277416a6397b0672832a47af6337b85e887f441af13d7b8fff827d43f5a0d7105464e5ee3ffe1e790502829c41ae21fac973dc278c19160a8b0b19824cc3c561f6b04b589c6a58f708010f848bcec3d0217d10fe8836dc79760db914dd8e2ec69962bbb84f185fcc181616330b99878ac3ed6) (ReplayFast.packedGroup 6 0x8893230941842c2a5d610b8482c242d620ac906768e1842f0e081b0ef58596cb48269a0aeb0c378c2f36085b1620877ac103616d30b938f54ab2c30c01044485bb41bc61709058482ac42d620ac90f588310419da38610b7885e1c10361deb05cd8209c124e2e9f0b2d878ec3f7616e32b9082f74d44209130632591861112167b0f3d8206c3c36085b05238b2daa0c30889066487b244db97fa1844494e84103625bf0564832b42e121f9b052d85fac3c361fc705938bf5aa743085b04138249c2e1272c105715b686100216831ab782eac13022fed0599858646c2169a19e2b89bdc135d71a1844495a841036085b0584824a41a5216151a1e87db2ad4308890b3d8211c2c2a17290fb65aa863fd6085b05848e44c19e209aea150c5bf447da24ef17f65b2861112366137908206c10b62c770584824a42c2a0a7b0f3d85fac3c360a87052382eb43ed96f2186f1859ec114e3732ab90c5bb486420ae3058e8588ab64308890564835b42d5a17092e1082b3a86430889174f8fcfc103617090564896faaa430de30b8985c9c9b821f26ac90c22243c4e09270593877ac10361e1b0af58596c1b0e0847052d85c2416120ac93d10ca4fc70695a21971089dd2d4430c010b8482c24527e2cbf341085a8411715c21844487e6c10b617eb040d828ec108e17d90b6487db2d0430c0106d0857c2e043168305a98ab54135540218af58596c72260a48b7e0c788c4abe3fdf05df9b302cf830889058485e6c3bd6165b050385c1c149215f5053682932fb830a6d0526828343ed94dc18ef585fac2f0e0b871c1a5170618020889063d829ec2cf61deb0bf58206c2bd6165b0fe38216c124e1709058482b8c457e0c410478829242d6272c18f588588aa5830b090bcd877ac16760abb1f2c5b306850209e50ef290604f18164c18b8496904161178c184448378c467e47410616828b4c90272010f778a47c2e460d7f04f882c244e3e0a4ca3a0c30042dda1fff3aa0879a41ad20c4f1b0087c9ce40217eb0f0785aec11097541bac09a9046c021727045382a9c3bd6081b0f0d85e6c3fd60b5b0b8482c24527e5a4133205d906722616b1052459906e402291f0b9185bbab4834d8104445a9063ffe720104f78a47c180216ed04f18378c3ffe1f5d0b918248c16fe1e1304f887c4c1612179b0fcd877ac2fd615eb059d82aec140e17070b2385c9c11760c850b4282a742e260c790ba9829343c9a15f50bd087f0c176239d4a6c0ce4fc4101758185768a47c11ba16dd0b918b9bc64d21fcd04e682f7c17ce2d6ea0c0c5bb41bc61fff052182ffce40217ef2d4082734f2020cfead40ca47c2e460cff04f882c2450aa0c84a140c7efcd10232690fe682734723e790105ef592063ffe0aff04e69e4041afd688184448378c3ffe63010416830b43f1e0aff0fb68211c1036085b05849c8043dde09f11e80835fc2cde1f85102f58c06180216ed2480879a41ad2550139008783aaa03590104f882e3cf2030c45102f564061612285505425240615da1fff2d008205c467e291f046e87b742d060bab05998202c64fe0b56bd00c2c0c7e155a01a9008a47ad4030de30489888d2e4030b85106f5480615da1f5d046e87b742d0609ab05d5858cc16660a3304058279c3e46391f15ff52006100224df17f685e1413a209990f688350441da171104f44affe13c6172304918784c3e262c7f1fbf8c9fc7dfe0d9704f88255a7dff0de3058485e6c10b61deb040d82cec157617270b3d85c4c1b2e0ba506428585419f20c789fbfc378c2e12179b042d877ac10360ddb055d85c1c2e4e1713193f8365c12ae0ba504f8831b444fe16851f85832641a723b9e993fc311449bd227f863685b543c992c7f86008378c3ede0bdf04f882c242f361deb055d85dec2e0e17270b89831b4174a1e4d0b4285e841ba925bf86f1859ec108e08a70b0a8b9843ed92ebf840082b842c6a08c105cc4aafe2e12293f058448afe1b6209b10b114b2fe180208890524857c415620d9b1feb831027e7f16ed0bcd8296c3bd61e1b0b2382c9c753d233f857687ccc6ade08b3046e8e3d2727f0cf11a6f4a4fe180208890f788f37a7c7f16d304b64b8fe14b6223f0f0d836f4164e16e2991fc214c1759223f8b7685e6c14b61deb0f0d8591c164e0a9d05de85b8a7fbf0aed0fb5833ac2c660b3304d5834ac65c616829eefc249c5d3e0dbd0b714977e180208890b938229c154e1deb040d8786c2f361feb05ad85c2416123cdf862082bc469bf0ab105244937e5fda0d989c6fc22242cb63fe510d04837e3e46305e9fafc22242bd61feb0ef58206c2f36095b0b8482c243d620af105244957e3d0a1e4504a28f97c60bd215f9e77820127cbf0aed046e85a0c13560bab0b1982ccc3ed60d6b04f187c8c12460ce31464826ba60bf2d1f04f14817e2e460d2317774be7e3c322f1e9bcfc311411c5279f8f7883102773f088906f18256c15b6167b04238229c2e261fa506368e4842c2a305305244ba7e2dda094704938ea7e153a16e3062e82b8a453f1f2d0bca833b42f0e1f870ef585fac13f617fb18644fc7e135216d0978fc24142cca1604938fc5c1c763f1deb0bcd4ac7e3de20af111c9829227a3f34610fb64b47e5dde0be3163782bb2723f09e713774a47e15da0d1d0f15858cc1356168306228a4cc51ad2a1f840082bb414661e33069987ccc60c61633049982ccc11660a210f358252c19d6172b1f578347267df0aed04f1828cc1a66356f0b1982ccc11ba0c030f35833ac435d2eef99d78e1ba6ddf0ceb0f0949bbe1b7e396e9d77c200474aa336305a08274279df08a50fc44b3be725e16829a77c311451ad24ef8519834cc2c660b3304d58adba7edf2e210fb0834cc66c60b3315b7cd2b43d05336f8f8485d243c92080c96b7ca6741469356f85198a5bc1a65396f9a978595a52df16330599826ac19d6226e9737c352c2e961633059987dac1756226f936a85a0a78df3809131b4b1be1a3a28d71819878aa70df0aed04f18784c526616330f158b01c1a3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4d0b5f56f2693920888b5e4c5dcc12661eb2b9e4c30042e061ef50ffd8301c3bd60a1b0af58361c188e0c41133b87db2f3930ae90fbc567262bd64dc105f5527262bd61feb0ef58206c2f36097b05fd857ec2e12095504648a8d2cd930de30b899f924114e7a49040d88202e593080117f68260419d20b98be64c2d9415521f0904f187e24118a1fef054f836bca8920d78b464d9184fc1216150558975842e1140c986f18244cba1216a312df8b8fc2d5a17030f7a51d2610021f090408858443dce7d7106b354d262e261ead2ea49352415395d4986618ac8418a54d49b5008268c5c7e23d4b2a4c2b0c13867e48bca4ce95490022fed0b0c8b732e29327a10b765452618821f6d1e50857aafc930de33f7885c4c3d6217271d8f85c22cc930d850bc2826baf4930de30b5885c242f361f9b0ef585fac16761727045d829e42e2616c304fc5512610020aed0574833a45d015849857685fcc13560b990f418bfb43efa24f50f9957e2618020de3058485e6c10b60a5b0ef58206c3c3615eb050385c1c1b0e1727042382c9c188217130f5687db412da09a334c482b8c158615f4b4c4c268c13aa164cb8c4c7c241b0a1e990bf9858cc16e6168b10af53a262dda0a9d35788591c3c8e094706a387ab43bd617eb040d8786c2f36178705c38256c2c3617093d1082c22c9130aed050e820fc50261756b444c5bb4163a5d0935788330c3d5a6f092c9082b8ade1375f115908314c506a16a70f538269c3bd617eb040d8596c184e1f9b32609b7c42e115d0984448378c1226432106698234c2c2a167b0f3d8206c3c36085b052385c2415921f6cbf04c3004111216ed06f18d2dcc8c23ddd0b0a83104bac21709058485ac415921eb10b5085bc43de2386106768206c2f0e1f8704ed8251c104e16270ef585fac3fb61e3b0fdd828ecafe20b1d174f8334c2cc557f18b768378c153a20610ff48d8f41b261fd9048983164a1c20c3d2cb0577c6b2020c64b6f8c2c24527e1662baf8c30043c4e0b270ef58786c2bd60c27052d8310416121ef10b788598afde316ed06f185c4cd5e21727045382c743bd6081b0be38d8f2d5e30c0106f185c4c2e4e1f270453877ac2fd6081b0bcd8289c3fd62081174f82c244f3e1662b478c27e445aa0a78b878d4cc42e12179b0fcd8216c3bd617eb040d857ac1b0e17270fad87a9c2cf608470b0a831149ae153718b7e87a0c604a08d8beb8c5bf43d067ab1043a535c62d1e1fff38b8826facae316ed06f185c0c2fb209d90fc98db72e2e35d610bba836e418be17bf068f9d9c2dce32cef0f41539c67066174ebb38c36fc15da0de33c3887ab42e260a530fd28334c5dde1eed0b9b9bf0485c2391f04718a4cc1ad6163305999b2c2f0e30aed06f1827243eda25bf0f0885b4c3e2642e10f7689ca45dde39b30b198792c199669b10f1f830042dea0a750b48825b418a60c4104468590c2f820ce305b585ccc19aa09df0fa587f52d36308010f8487df4cd621611065a506c6111216ed0b8187ab42d925ab11b6e82762cd631e830fda9eac65f520daaad58c22241bc61ead0b6485c4c2fb21fa5052c5f2c65c42392eae58c5bd43c7d6cb1b2c8878ac3ed60bab151082d9a89630aed04f1878ac3ed609eb1e8483472a1630de30f5685ab42e261fa506975bcc619c608e30ba19bf02ae631e6b06b5858cc16660b7304258e95419c9733184d687c32a66308890b1882ac42d620ac90f588232492623268aa98c2f14138a36091bcb87bf4136a080ca498c200415da73d12de887e14bfa25a312ee8878541a2a165f3318c7d0c19c62d110ffa568c615da09e30fff8260c170617830bf1879fc19c6096b06b5824cc16660a8b04e5828ac175617790ffa85fd41aca172d0f5a82ed43d055fd18b3f87d0c19c60d6b059982eac5b2a0bb90bab56f4612de1e6f05d797742e7a30801057687ea414d2279304c757746e1a266e12a689e7441b7265d18b9b91746723e09debce8c5f5483a20db90b9b9bf0413ce459122285074615da1eed06dc8278c3ffe2729177782f8c10de17430671825ac1ad60933059982afc13960a2b05d5820343d061f7d0b96553463e1209e30ba2823142e3e0daf0fa18a95ae1a30c010bba991847bba0ced1c3085854188217870fc38206cbac21deb0bf582dec2df60947104082c2413f617fb0f7882e84dca20aed0b768c754156a425106ba82574153a1f5d068e878ac2c661e6b13889a682dca3169d312882cd43e2a0d55055a831141aea0b7d043785d0c15d23918b128c255484a3209118ea5f14611120cc90f1285c2418b2179b0ef587f6a88a31f0905768278ca0c264612fb0858543cd60d6b0b92975842c660b330b8482dcc3c561f6b05d585ac43d621f89068e85a0c10de0abf0b2b82aa418061f430fc28824c3c256591bb8891646180209df0b7a878fcde224c9131488206c3fd6085b0b8482c24156216b10f588310410de0abf0f7887e142d7e42e11b718fcdac5230de30b3d8229c2e260a532c4853246144a1e25043785b3c78ae16fd1194562464b7e1615065682e94157e0cef05c290b8419fa3436b788c7c4c188a42e0bb88c2224bc220a4904ad82d6c10361e1b05538277c2dea1e3f328887c4c85c20b850fc29d44619de55119e80821baca2309e306f185c4c14a6379f0f35835ac2c660b330fb582eac6b6d5e1186e48300413be16f50b2b878fc8dc20ae527709d04410361feb04cd8216c58ee63e10b848e44c1b021fb0ba08c7c2413c60de3045385e9c83c217130f16835b414a61ed3040185a0c13560dab0b19824cc16e60ccb0fb582b2c3f120cb50f0987c4419fa0874b1f0c300415da1feb042d83104161239130520833c410de0cef0fc28c17cdb423553174482b7464fd41e186f18211c114e24610fb653b863e261625217099b863f0a086ea370db2843e2642e105c287e1419de6aa106d28d58285c33c6f182f5f38611120de30fb687b2415920cad0f5685854b84216230b8985fa4174a33eca870c30042de20da1045c83192bec3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb04fd8281c2e0e09c7061387d6c3db608bb06bd85fec1a0e1fc70f53859ec100e08470f7d858542e4a32692eb085dd4c80a5b050b89901e43d5a0ab104e485a44860a1ef4ad82c378c122616d312df82934195a15f4a182c30042dda0de30b89901e43d5a0d8105588354413921ec1054885b0418b25a050b26932642e6a15f5054e87c34107a0bdd0be1822e418f25df0ad02c5bb42e060ad5054e8340ce80a0c65064c82a1418f20bc30efc5d016134a0a99045c59016180216ed06f185c0c3c460cd30b8987ab43eda098d05c696fe4156209c90b4887b043dea1735264c880cab7f30c01062094fe42faa7d78a9fcc222415da16ed2fbc9dc64ec326f19317c85ac411924af9054e8288c3eba0c5305be831141b7224ef0f41826ac175616330599878ac10160c5f0b478277c82320d1ca57cc5c0ca07172f98b9782334125d62f98b7682724c3b244f9058e8318c134a17050ba887e8289f316ed0b8182a743f460a790bf485be43dea0a23053a8314abef31eb11dbb5bde61bc61713203c836b4148209c90fff82d5c17725168a5bcc5c9c4bbe1deb0f7890de62f360b08bebcc7ab4e4f26579058487e6c65ae5978b2bcc30043de21f8d28a4565e6180216ed0bcd87e6c18b65d610ef585fac143616f50af5835ec3df60c410b6a93264153a0d550bee85cd2e4f31fff05fa87ac4159a1709041587e6c10b608b30bf58206c2ed60d07042387db4131a0b0d0b21831142ec5407986008378cf1b20b090bcd87e6c10b60c5b0ef585fac10360a1b0af58346c3fb61e3b059d82aec3f7609fb0b838361c2e8e09c70b9387d6c11760d7b0bfd8341c3f8e1ea704038211c3df60cc7062085c4c3e265ab9062f85efcd1715ab985768278c3ffe0c7d053e857fcbac26c390bba85f542daa1f0329b482eac17ea0b330be582b32d1730801057687ffcc67208690634829a4121e084f361c85f542daa5369064b82fd417720acd062282f2c2c6635b2b19cc2bb42dda1fff2b1c8327c3d5a5d61361c85dd42faa16d5264c85bd4a6d20a9d05cb8787c17ea1f5d05dc82b3417962ee10be5558e62dda1fff3f6c9b0e43fbe08cd053f87ac41b5a71d9054e827543cda1e4cb61cc5bb42e061ead2eb087db4807209c90f5894da413aa0a9d281cced44dfd21ef4a01cc3004111216ed0b8182324c3b20c593aec94da413aa09a10bd082a741a0608b906329640418f20bc30629835743bf175d99dbb87a34e3b222f70be187c3418a616750f2a5c76676a20dc30f86587662e061e910f7a5fb663ffe17d50b6a94da43c9a0bf50f58836b42f5a0acd04e482f2c2f961633059982eac1b724cd90f365b36618aa0a9ca66ccd2dc2dea1775240c990a43d0578d98600822241bc61ef104f8831044bbe15eb0ff58fd7c2e261deb040d87c4c2f3616db061d833ec2f0e0ac70be385a9c2e1216310b5882b2411924e5919345d56613c67e590bb1879ac1ad61633059987dac90320bab0f098354c2d057e5984f182c8c7fbe1e12a72cc2bb42dda1fff0b8187db470c217ad0bc685dd4f13217d50b7a8311499320a9d051187fa43eba38d706dc82df42ffa1e8304ec826ac1b560bab0fd585e642c6609330599822cc14660b730b85878ac3ed615f305458202c2f960d6b0fd982b3418be619934cc9da642c3a0a1706db827b4f33317573ca4857bad3330aed04f18260c1b061762b0ccc7c2413c617450462836bc3e861778bb4cc200415da09e30f0992a6410d20a691ad952a6615da0d1d05a185d8c164617d704d7821e4f3914c998b768ed442e6a0c5d042e8e35af13376193b8c9bc64c13270998b2f82334173d6099bf8c836e4ce317f1984c782334111d6f198f3f82334147d77198b8f823342c3d6719a70c8288c71ae0b7d0f41893bc13560dab05d5858cc12660b33240c82a2c101673c91f088311482320ddf0bd78333c16861ee904e2823e2823308cd045b8779c62ae0c6ea70cc5a74cc317619841f823342cfd661985768278c9032163304d5879ac3d06168305be8e35c2c860c452c0c834741a560b3306758784cf03316530bb15606615da6819846e85d8a90330aed04f1878ac3ed60d1d0f098300c89616fe984fe8a8d29fd30de306699efa2afd30c01063d8f2042cf57be986008378c95d20b090bcd8216c3bd6081b0af58281c2e0e167b0423831042c2a1fa50b69829343c9a15f50b6a907a4195a1f6ca0f4c7ffc2bfe1dff040b87adc109e0c9f05af832bc3fbe1eb914c882d5a95d30c01044487ffc3de20c410af58fd7c3bd668e90bcd85e1c2f1a1709056487db4137d68e986008378ca6d21deb0bcd831ec161216150f7885b4cced20c40abb4d49a464d1676985f58306c7ebe17eb050d87c1c3c0e33d4a9b4c30042bd60a070b83831042bea1ef10b265d5a62c8e094706a3877ac10361e1b0bcd8256c2c362abea8b4c7ffc3c221691054885cfc16ae0bcf047a85bf43d0621351277826ac5fda1633107682b42a4d316ed06f19a3242eea57a9055885c242f361f9b042d8296c3bd617eb040d8786c1b0e16470b9387d6c3d4e0807042382c9c81925348abd4c378cd1126aa90489974242d4645c13fd0858542d621fa50b6985c242f361f9b042d8296c3bd617eb040d8786c3fb60b3b0b9387b6c147608bb0b6387f1c108e25bf059382964d1e216ad20d88c444f9c16aa9b36487ab41b7262a8a954cd0b415d962a9a7448378c3eba5f890b479648410e2714932a48364c2d86165728548317cbf927728a854c300413461ef10b71831041b7a5bc939e45dca62f7e1737060087c2413c64129309487d14118a08e706d78587c2f0a16f506de967243c3e16e306208788c1b4617c105b795124140a39112c24584a6ff925228a094c3004142e2d950f37826ac175617850b1982cccb3920a330405831042f8272c8a914c279c15da442917f687ccc49de08b30b9583474c8531f7d0f1f510a6180259c90f1f821bc188217850be08e8b4a8922becbfe4c5bd413bd5fc9860085f54e7925bc9062087bc4157e) (ReplayFast.packedGroup 6 0x1fdb0f1d82cec1576177b050385c1c2c8e09c7061385c9c1b4e091b0f8d87a6c3db60a3b045d836ec1a0e0a8705a385b1c3f8e167b042387bec14920dc9203a941d2e0eb17d323a4541d613ce168f2b9a501d618020de30578829b43eda48b5261a822b47c2617131c6f99ad47d460c4106d882954f36a3caf05c88309415b245b534da9dad4fb8145b58bd194b02f36b3a11056a85cd2d36b16ed06f182a74795e1de9056c87b642eba09350f269dad615321f530f9c59ad6180216ed052c82d441b02227f0b6a83644174617a3062682a7414f20a0d0b06830342e6a165d042e857e417b20b24a45ac378c2bea67c1276a82eb4189a1615048982b54ee6b0da5063155cd63bea7bd5211a94cd42f4a25f70b0a9ccd69daa1f6ca99ac378c14b20c5f271a9b2842c2a71a106d2878b43f266e95249a95754d26b0b850677524d615da09e30b3e85d5c3e7e17cf0be982244fae14e35857293b543eda41e10b368589418f23bfd06df957543f0a0b8504d7508d6bfaa0c5f261a8347ca8694c35b650822b4e34154358f6282b941b7e55d50fb28378c9aaa7d550b899078414a61e2d246a57f561bc617a512fb8fa8c2c2a1f6d042996752f7ab0de304dc82ee46b2216970bd2897dc7d462cb30b0a87db4122659d5276a55756872a1ec505728347ce3a959d58600831041b627cd4b8eac5f4cedaa4ed520f087c4c124a1625264a53b56647e0de2bb6ac30041bc64d553eaa85c4c83c20a530b36878b491aa3ea306209f35614aa170d226a8308c184a0af905c882f0289ab16ed058e83174d1ab0bd50b9a523563c7e16ed35aa833f43d0609ab06d5858cc12661eeb04c98590c580e170d0fae9b362d6ab0aed04f18784c6fee1eed326282cbafaab0de30bc98214c16194d55860085bb41bc60bb106d8831e4188208f12c2a82c9412261f130bc98214c77fa1f6d048685eb44bee0c55054e87d74d8aa09e33e2a8dfdc3c260ca50b52830baf8ab08ef0f92834bad8ab1e3f04f18dfdc3c2634d738108580c165d5855860085c0c124a2cb31969907842cda095104d087a843c1a17350f828e84414c67a00bdcac2244a6e15b958b818295418aa0d910efe87fa417b1439584448378cd942161538d087c4c2e4a0da50b948f84c2f4a0b93053c829641a3e42953dd2827e42fa66694b74ac3004cae20dd90b6083642cd2b1f091d99821bc3f126f3106e295cc42cad5295b2b88ef741b2142958be99625477ba09b1264adee94e92b42e10b6789ca410de08fd18ca562561b221fb132b887be4f74a17e90b4e90b82fe2b08890424859242fa67514bb8ac5da417315715840082bb462ae299d068e83664173209191f2b54c5615da72c9126f8bfb412320b99057483472ea2b088906f19499415ca0cc90f64828943c4a0d253e2885c242f361f9b042d8296c3bd617eb040d8786c19361e3b059d82aec140e17270fad835ec1a0e1fc7042382c9c18f2171305299cb942faa481504dc82ee42d2d48158fff900542eea506104df50056bfca0d1f3af257f961bc61fff0eff820bc12de5061182987db42dea1df5047f8234c117e2e3f0b7e96b943cfe1f8505a68e8daebcb0de319349418460a61f6d0efa8234c5c7e0c5f04f396b942d1e0dbf3dd29bb962e6e086f057687e14cdcb2eef0f769bf04cb215ae5868682c3418aa0c22b972c7ffcf9ca305304df50b9675ee0c00be72c77d464d20de3283087db42eea08d3056999594b8ca0db9040087c2418be77650440832042f121e171c8f85b9aeecb5d65068f8300475ee17bf0b47992242e6e26ef04978377c2f5e1f8516f1575961b1e0bdf0f8f823fc196e391eb2b2c5bb4bef216e31f9f820f43e72088506dc9e9942cae09e7068f85efc13be0b2f06df85a3c2e6e2190bd32c78bc2ede1f97040c9992455395265b87895da4d74a5465193457196e8ca0bdf0466821fae8cb174d19ee5519690ca17090f589ee92f0cb1f35059a829741aa948658bcd8216c3bd6081b06c38211cd40225bf06569ee92ef4b177f05a6859facf4b08b705a6832daf74b0abf2dd2c2d342d7d6ba584469d5a496f265850f78827c4914a64a50b0a85c9464d20de32e5282ac42e121f9b042d85fac10361f5b06838211ca54a66a50f56832b42e260cd3279259a96180209c90fb687b043f1a0d8d068693c92a54b0de325a29d61419a61712ae52c378c9fd240790b8987ab4caf164a58b3d95fa410360ab1042d85c22914b1ffb0403877ac103615eb0b2d8216c527e1708a792c2bb4472616f50bba914943f4a4fe932128d64418be0a41060e85874142e0db704f685fb45b2a0aaf1cd48e2328a4b0de30b8185c4c80f21ead055885c242f361f9b042d8316c3bd617eb040d8286c16761f5b0b6387f1c3d4e08470f7d829e413921f6d05488d5542f1a4c990bfe8288c18a56425844485bb41bc6170305298244c3f4a4fe91ac882904156217090bcd87e6c10b61deb0bf58206c3fb60a070b838246c147616c712df829643c5a16c932b88ef543ffa4749056a878d4153a0bc10b4e82da4188a0c5f2f6299b145c3a1eaeaf62c7c2413c617450662939c43c3d66c58b4799d14614264c5366297314b18a0aef049f87b3c85421e56ae62d6314116d6cc58b9b87c244bb20a510fc45931613c61e1315d48a0cab18b09432862833f415fa5b20a862c7a0c13560dab0b19824cc2c162da90f75896843f31674586eb8253c185e50b1215087a5a968b088906f19411412261fa527f482904156217090bcd87e6c10b61deb0bf58206c3fb60a3b0b638296483d25d6112df85dd43c5a16c9065685ab4cae277193b0c9bc64e5f21eb923a49fc64e13208011850888f43dbe0c57049b8333c11222ab51d2a897642dfa1fc1109a85b42a08b0de30fff85c4c80f20ab10b8487e6c10b617eb040d87d6c100e75850aff877fc102e1eb704278327c16be1fdf37bc8233414fd7585aeb087ab447a9658586f185c0c1612179b0fcd8216c18b61deb0bf58206c143615eb068d8326c1bb61fdb0f1d82cec1576))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d0fae85f4c188a563d3b1e8347c2d1e4a3cbb1ed99742cbd563d8bbf8b6542bde77a505d58228c7aa94a3d855f930f469ae5ba5182f8238c168627291e88530f613c62eef0f0982d346fee0d3ebc1ed00841111583d8600822241bc640dd0494823c4d94271a10b0a87e4c18f60a7b0ef585fac2bd61f1b0f4d831044b6e09c10fec54f7611120cf104d28d322fbbb1ec5057283094124a0db904008222415da0de30622957b4813a50dd0678829242cb61e5b0ef585fac9cba0b870bd6825b411a60a530be999374a9ba0915068a8257c2cbe0baf0fa182d3419c63e9506465537613ce48dcb26ec59fc5b2a1e6f3bd287d0c4a9148dd855f96e94a91950dda06e85f4cd6b940dd8600822241492165b0f2d877ac2fd6169b06cd87ec41b0215f0b5aec22242dda0de306e4834a411e21e29272e877ac1bb61e3b0b2385c9c1b4e171305299c87410060903054e85a74dcba165f0ef392bb2dcbb665d2b2e53976190e1787399a5597614a67c5cb32ec200415da0915068a8257c2ede0b4d04518f4f47d2a0a8cbe2ec279c3e1216ed04f1966743eda41e10bc38206c3bd617db04a3878ec1b4e721d04018240c2d060a9d04d5836ac17561fab0b4e858cc12660b330459828cc16e61f6b0af987bac10161fb33ccc8bcdc3f121e1305a6824b4e139599d8b768278c3c5a4ed50643877ac1bb61e3b0b238369ce43a0803048185a0c153a09ab06d582eac3f56169d0b19824cc166608b3051982dcc3ed615f30f758202c3f667999179b8784c169a709d84a1834fc19fa0992a04ec7c7c2e3e17d305a6953429e3b0c0104448378c17ea0bb106d89f0741a5209290678823c43c524c35163b8918c18821ec504928206c17d6161b0b89834ec2f4e17eb0f0d8294c17b60d470622836e4e43a55ed0401987b42dda721d04018240c153a169d2d765c8762dda0ab90f69824f415317c1d8600822242dda0de305248596c3cb6095b05ad877ac2fd6081b0f0d831ec2f0e093b05c387fac128e2081055383104a6da16151c4987b14124a0803062285c4c14a60903054e85a74abda0db930f696bb2abdb0801057687ea410d20a6905078d32c1af224930ff9587b63e1209e30fa2823143e3e0b6f0be98228c2d060a051c88826aab5db0c5f04f392bb615da17d30b41826ac1b560bab0fd5858cc12660b330459828cc16e6170b0b45878ac3ed615f3040585f2c1ad61fb33ccc8347413c61fff179b8784c159a17230bb18350c135e1fb917cf54db682da0de2b1b6c22241bc65e6d3196930d41492165b0f2d82d6c3bd617eb0f0d831ec2f0e0b8705538585482db1fa53bba8904abcdb08890b768378c2e0657ad0694824a43c52706d359687db42f0e1f870ef585fac2bd61fdb0f1d8271c1b763913062c85ce4164a0cb90b1e8244c1a05706d8b768378c2e0616153650831ec12261deb0fed8a0daaf5b0c01044485bb41bc6170305248596c3cb6095b06ad82d6c3bd617eb040d8286c3c36169b0b6d87cec18f60c870bc382a6c1b36093b043d82e1c1b8e173b041d82a9c18b274ad0b0a826943f4a77750af885c4c3eda0d810b509438417262211068182c742fd174ad86f182b949daa42e51c6a87db2b15b0aed04f18d64418be168f388687b1415ca6e2d387a8279c2fa6718d0f3e85d5c3e7e7b950be75acb6ca1a4ed51c898ec04190d632d86f182ec4ca5a2c7720968206c10a60bbb0592594b611120a490b2d8796c3bd617eb04dd85e1c170e648ca096c22241a523d1f163b5b8b611120c250492943341b6267cd39168292458ee081b20f05c8b6180216ed0b2d8256c1ab61deb040d8286c2e3616db061d833ec120e0ac70be387fac2c0e083b0620877d414b20ba12dca85cd4121a0c5d061159f361802088906f1835b43c1a4ecd05248596c3cb6095b05ad877ac2fd6081b0f0d833ec1b8e0a2705d387fac41020aa7062085c4c174278cd0b9a87b4c74220a62a766c30042dda0cf104788b1dc1882081b0af582fac178e17a71659877ac2fd60cfb05139e3343da60a630f1e8e8442e6978cd8b7685c0c16063a11051e85cd2a19b0c01044485bb42e06694d276a8321c150e16870f43877ac2fd6081b050d8596c3fb6177b057d8266c1136163b0f638292414b21fb112db823c413820dc126265a536180208890b7685c0c889a0d290478907843eda081b0bc387e1c3fd608fb0b7d877ac2fd60c410fed828ec2d8e0ac104e08370414b24c4d85ec877f4163a085d346a51136180208890b768378c2e060a492a908596c3cb6095b06ad877ac2fd6081b050d85a6c1876178705638366c17b616bb0b9d820ec3f621f6d063c829641b020ac104e08234c2be20bd90442877f4163a0c98b8c6c22241bc6488d05248596c3cb6095b0ef585fac103609bb064385e1c170e648d3dd293b543eda096d05298244c11a60b251e809a4d4a91b66e50576592361bc60bb105928244c115a3834a446c22241a52770d163b82ec410360bbb04238e04c1649770dbdd298c34722616250af587fac3bd6081b064393b5483c1630db28687db43f0e17eb06dd82c943e260c453a4a594361bc60853276a82c94130e1e1b0bdd5c43611120de310db9c0342c2a3bb9063d829ec2cf61deb0bf58206c2cb61fdb059d87c6c3d361edb0b6382924c9820a5936509c684986a0a790f8982e4c3c5a5295249a9c3d486e9700d84448378c2e4a092905248596c3cb60d5b05ad877ac2fd60a1b0f0d85c6c2d3616db0f9d8321c2f0e0ac7043d82e1c10760aa7052c9ddd43eda1e2d294a924d4e1ea5775045682ec42e2627e505298334ce0ea17d337729cbd4d5ea6b550fd782714159d6af585e285f141a9d72f58f1f9ad5419fa1e8304d5836ac2c6609330b8585a2c3dd6099306b18350c12c62be704d75c3d63e1209e30ba283314172e1e1f0ba785f4cf72977759f1f8378aaeeb0de30f1682eb417265295048987c4c926a0c65068290dd6188a4294bebac22242f361f9b042d8316c3bd617eb040d8286c2bd60c9b0b2d8236c1bb6) (ReplayFast.packedGroup 6 0x16fd04f45d44efc263a5505b987dcc2c660b3306a5826ac1a566e70a889c5f4cedc662e3182f5f84e8fc61ed0af09df04c533a089523095d84eedc64612ab09c93bc19fa6a12a309c2bb4c5c65c63068e5a84e13c60d3329548d5bc16660c031b775f04e15da16350fea8a674a5520cdd1ab75904e15da09e306a585d2c5cde16330599878ac3ed60bab3ff1c7a0c3efa0cfd109753f8efe2a41c2bbf1dfc54bd8557e3867e97a8c3c2547e384d982ecc3f6621350b1982ccc11661e2b0ba587eac59dd5de385768278c3dda1e9d3c0c8780acbc751a30b845178e168a5522bcf1dfc54d20559e38b1987dac4da949e384d982ecc3f6616330599822cc3c56080b0fd5889b2edc70aed357187a0c60d20bab0bce8aa62d5c70aed04ce8367452921634b171c2bb4d9c60cdd056e8a582d9c70aed0b418b9bc17560a350599827746c2158e386769a38e9e4608eca471c2bb413c60add0601823741b3217f30605858cc2e661f6b05b58784cf6c708930bb156d8e10020d9905cc8586461e953638576834749cc61e830b4182bf43e120aed04f18347418060add06cc85fcc10161633059987dac10961e130ba287d1419c94e638400826ac175616330599828cc10160d9905cc8246461e9526384058a6546f214263847e823a445c15c638400878ac2e561633045985fcc1a961f3306cc9a18e146a2ebf17065c18ed7460a48a831c2a742d461712a031c22241bc60d250f648b2529f471e2b0b95858cc116609b30bf987cccb3456ba391a98378a97470aed21e194e8e1b32367721d1c20041b3229952c115b68e16e66aa30b1987df466a565a3b8d185c228b470acf0bdc834bab3473a552f015a68e185e17b905a75c68eec820888a8d1d068c111161a385a690b8283472c770f5882922bd471fb31de6822cc18061fab0b4159a8e100224df17f68e18c1a316aa3857682dcc3ee616330599826ac1a563e76ae51c26a42fe16ca38fa185d8a9947085b0b7d99c8aa9470889102a8e18414da1ead05245a28e2ce61e7304b9858cc166617330f1582eac3e966e70a791c2224c8460de2ab91c7b5418816723b31185c2416121eb122fe5ac8ed7861ee2a591c22241bc6095b04238229c70c208ed0456832b4f0457523b3119548e11122aed10369688c2e120b09040d8256c108e3861047682b241a520a48b711c2b542daa0a9d0b2a83102cc470c0106f082f8418815a2384a38249cdf854a2384448378c2c8e09470ef58206c2f0e095b04538e18411da64238b5682ab4f047246105245608e2c320980b411c278c2c260a1706db8b654486a39b0bfe1c2604bf870919068e5bf0e2dda6bc31eef87b8c3e6a08b50f1e82d7415396bc3960685bb297870aed04718338c2e463e54a1e1c20043cc208e104c05b70e2dda0de306d187a8c153a0cc30b895e70e93861ef70fa6821fa93870b4d0666827daa38709a919a882822838769031c0697b0e2fa672430b479a30c11127cc305248596c12b61deb040d85e6c3fd658c3226150b0e5c220baabe61cb1dc1036080704238e38489860a6d16fb5130e2d7e174d04ef5630e47020c00b461dd50c188a0db920618347ccba140c3840082bb413c61e15048a87fbc2ebe0b9f0fea8b9bc1a96174b0fa5858cc166617330fb582eac16d62a52b6a1c57bc7a7a177ebaa1c2bb413c61e1d04c18360c3c2e0877051f82d8c3cd60b6b0b1985ccc14660c0b0fa58311410020db9175f8a6741b3209810b90828d2e4870aed04f185cdc9f061e1d048e8260c1b060a130f0b828fc3cfe6f1905b1879ac16d616330b99828cc3e9608d72fc1c2ee4b44220e2a7c1c31142d1e0db939c159e0e13c60ce304718df5c1a864b8386918f6a2e707080105768278c1a3e46832e32917443c2a09150baf82e7c2cbe095f0fea8db8c1a961f4b0f41858cc2e661f6b05b58338c11c60893156955a0e19fa42e0b341c5a741539468384008300411120aed2781877ac2f3617090584858c415e21ef105248256c10361feb0620826c4fe061e15068a82e7c2cbe0baf0466998c2fe0745d104ef82334157d4f0384448596c11b60a49060085bb415e20a6d058499f042f361deb0bbd8281c2e0e0c270afa831343c7a790304d083752f2071f291c909dcd2d20717d50b9b9040ae2070cb733d28817c11c541038bdf9580afc0746fd13cf5780e100224df17f68586459995603860082224b9fa38e1040d87fac13360b9b042d82dec11f616fb04a385c24161245fd377e91bf441020c410fd8823c43de20ba10b50859e414920b350f2d8356c482217eb050d82b941276083b1f2885a3c1a3e0c4529fec5f4c157e2711067782cbc2d7e0b4d0f9282064433965fd85a68db8a8bfb0c010444836c458ee0c41052482e842cb60b350ef58783459ad6efda37e93bf6180216ed062082e84f0c946fd8600836041b822fdd059a82f5415e209f1149f8dfac55b95cfd8600822241bc617750b7a9f5d42e120b090b18821c4997a0af125bc87bc413e20a490b2d8796c12b61deb0bf58206c18760c870bc382a6c17b6093b06e387fac1aa20c410520836c4158209c104d8831141b7256bd048987c4c2fa6617d062f999f2c2fb171f387a98664124a0a8b0fec824cc16fa3654b33ec200415da5c7d0fd4821a414d209670b078283cabda0dc538c4571f615da4fbd050b827b45b2a09ab06d582eac3f561633049982ccc11660a3305b9857cc10161fb33ccc53ef615da170336de87d743dda0d03054c82afc19de63bd0fa1821bac77b75590b9287c9415720b2eb6dec33bc13ce080104f191af49d7a52a91bfb826043c2616190591832943c0a263d04cb87d0c3cad4ebd849f87d0c3f5d56bd86f182eb46f2546bd8f1f8200413c652a91bfb826043c2616190591832943c0a25110bb1532f6111216ed06f1962b4c6da1659278e9f774436e53dd2c1e826c41b72783d0ef585a6c3e760c7b0bc38585412521fa505248796c12b60b5b0bf58206c3c360b870b9d8251c154e77750b8987db43e260b930f16888442bd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb040d8786c2f360b5b3260502ae2dda0de3043e825f41afa0b130b5785f4c3d7a0c452fd9984ac74aa1ed127d985e44f5961fcf0ef785ee43c8a09a5065c878ec12760d3b0ef585fac1036179b0f2d99302c2570b730fb9833cc2c660b33045985fcc13560d33069585bac90555a2bb7e582dcc3ee60cf30b1982ccc116617f304d5834cc1a5616eb062287af415da09e32415831f47199482b936a85a0c80561e82b015c206cdb15402b8576896b450da24deb7e5ce954f296088906f185f4c3d7a0c453ed997ecc13a21ed10f0885e44f59661cb0416830b42c5a1eef0bb6879143f0e08470bf58206c2ff62081042a825d2c3976d8b36199362c1036085b04ed85bec128e78cb2365c791419dd7acb85769facc9f4617f304058302c2c660b330b9985aac17560b6b0b4187a0cbbc648e3068e5e32e161216cf386585ee4165d70cba1e9827943bca36010b9387c9c194e0aa70ef585fac14361e1b061d824ec10760b5b24199352c10aa3e510fca829643fd209d8a6a5c5bb45fba283d054e859743fb1794b857685fb42fa61ebd0622883d413560bab0fd5858cc166608b30519877cc10161fb32cd199a8ab497678b043e8585c2f6e0a4f0b4f8237c2dfe17ff0efb87cfc2fa616f5107a9b0cc13561fab3311858cc1166728b26c582dcc3f660b3d1d2a87b4410a20c4516e659e2ed516668b1d2a93a2c3e121ed11520821443f1260b3112088f5c4bb16d8b84539ba2a9b17413336198d8042e4e08a70ef58206c19f6094738195c62e166a0cfb0b7d877ac103617273745cd80497a54e8b97f687ccc77da34a0b345c26cc6d2216330f1588f5ad5171f732e458c282e51717d3107a826ac2c660a3317f65722e61a223d6b645c5bb4e116089d064e82c5c2cee0cbf0bfb85bd42f5274f2b845d72c4177e408ab045d182c13c5408b852f9bc2afe1736912f0587b42de17410b0bf285ea416ee16d70fbb879dc3bee0bf70b338799c6c82165b04ad82d6c3bd6081b0f0d8789c128e71331eef82a9cd78608610f719ffccdb860d8506bb5042ee3e61e8f3d055782e3e122a410428982cc59ea30a138595182ec4e63324bd05c579c98e616ed25e99288c10366bc30493904ccaa66086133e982ddc3bee0bf70b339ffcc3d0a0d850bc28f77c3dc60d7735e9825daffe70aed3cf98239474aa0b730bb987dcc4b5a1633049982ccc2fe609ab0f55834cc1a562cf510068937c3d06168306ce82b74d5461e02bcf9da7ccb3e717a90b7b5a7cee3e609e735795c7ce180208890fc08210418620a31062487edc2cee0b370b6b85bd4168a2aed06845abce2bce0a5f0b768378c81e60c9d0689832fc2fee16f53a79c2d1474ee1e270493877ac103615eb04239988c19da16ad193b503cea6e6170f0f4f8247c2eee16f505a29f2cc9b266b7327d987d3ad6e717b90b1797ecc856553738b7b82d14b9620c010b76949cc2cd21e6904b48593c151e4fb32fd990acc3fee09d10f688303c3c2217910bdc999cc2e720ae50fd29b1cacce71e3b049d877ac2fd617870f2d87c9cb1c5527385df9d74ac4e70aed0b4187a0c18063cf4b639dc6cc74654c73857b9d1ce168a75d2aa39c7dac11d60ceb0b19824cc166609f30bf982fcc1a660d2b167a9274abf6709b32cf19278a9f677db3136a87dac19d616eb0b1982ccc116609b30699833cc13a24ab30f685f6ce93c609d10f68996cc59ea426329b1596ce1a56172b0599822cc3ee61f3325595c6ce2d5a406306768b58413b17eb3af01836643c322b2ca759c7dac19d61633059985fcc1a660d2b167a94c52956708010f8485c441a22276ca159d92cc3da17cb3863d859ec3bd6081b0af59988ce26564b38f848a90410a260b3167a88034e16725d9112087e22c16708010f84834ac2e560b33045987dcc3e661f89112082602f6671e2b069585cac2c660b330459859cc3ee61f3322c9574ce13a21ed10b888344441d955338f878307c3ebe0adf0fcf87ddccfa64132b899c5becb44551338636829b4e0c541338b7a9288c97a66c33040d85bece06556338f9685e541219463384008b3d493c61e2b0b9587b442c6608b30b3987ccc750a17f0b619c7fac74b2081b04ad8229c9e463860bc19c5e54507a229eb419c7914c981483384a29968ae0670c010b76822d43e6a1f95042a95c8c15394fd385b98eccc2c662932b3e9d988c2dea1feb040d92f4ad7a70da3120652f4e12b6084704539a38c70c143d3bcf19df8afba708190f025774e6dc61e82b6e9dae8c71c14dd38bd49d74e7e9a7522aae9c20043e121ed104e882c443e22276ca4e9dfb4c173171d3a1e183664f5a60b98a0e9cbfb42cad7ed3840082bb413a25e03298a99a8c1a821eed04f45eb4e10020a090b04834842e820980a969c243c3fde6cd2a169c5f243ca17cd386228d54ab9a72c8904d55b34e1b72173722698347cac26299ca269da94c872650d32b099904cbe265e12a869c20043e120aed04f187d14198a081338a9858d4146a0c953ca9858cc13561e830b418e4bc19ba092b0b95824cc11660b0b0f5587ccc3c06302904c05e54e10020aed0519878ac8d25715385768352c2e9608cb0b1982ccc11661e2b05d58282c1a3a1683056e831141b316a5386e982f4c3eca7053068f8200415da09e30f099584c3ed60ceb0b1982ccc1a960d2b0b1a99a4c14697053857687bb43efa08950b1a8352c2e9608cb0b1982ccc11660a330f1585aac17560a0b0641836645dea1e02a1c9c225470d17d939f6a8d802bb271f7d2b415b64e179a65e2a6c9c22241bc60ac50b62858528b270a090b04820043e120931059889422a3275e9305045864e10021f0904b88cfc2bd2708010f84858241a623b75128459a4e192a4693868e87d5413015a93840082ee4ac262e213a499904cea261635051a832549927092104c05d24e11ca26d50fb585bac2c6608b304d98352c19e609d1051a87c4416222ba0af89c200415da1635051a82254192a178504c085c843eaa0d1d0f15858cc13e617f304d5826643d06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16cb06059c11c10021f0905e887f44850d70478fff94c5415e9604784a29e78c6c0217270553877ac3c36179b05ad920ca8f0f0c150b728579417ca17373ec38216c10364387b6c58c752fb0f17090584858c410e248872a43821bc3e8667830f35825ac16d61633049985ccc1466170b0b45878ac151609cb051582aac181653152143821e41146640719c687c94fba54287857687de42ef20ae906e2954c41a39548784d885ac4f07a1deb04bd833ec9df94887860085ad4db164a2333398206c13360b9b047d85becba0e086f1e80920cc7226249d06ad82e842d420a1b29fe9856c16695d078400830043ffe16790fa199e0c3cd6096b0b19824cc14660a8b04e5828ac8dfa1fb10620859242f820ba104c082cd419d21f15047c82034178a172cb903c2bb414661f330b19822cc2fe6172b05cc8366415d23676b203c27142ed208f8bc03c26ac175616330599878ac10162ef5126f5001e3ffe09e72f7d9d7ecb8ca0b4d33d282dfc2dea0957069f9584c9eb609ab0fd5858cc11660b730fd99b7ee74aa4dfb97f69574aebf762eb0f3582dacba7616330b99828cc3e9617371934972c413be5f830b2b57bee3ffe09bf040087c2415da5c7b04309d9ec81f617d1041882c04cf4a7103065b879ac16d665fd102f858cc2e6616830f258372c3c561f6b0fa582a3466ea0cdd046a503eec2f6517b3175879ac1ad60b6b185e974ec2c660b330b99878ac17561f4b0b4187a0c725e5d7abebdce6c4e3a55d7ba0bd87c5c19ae0857054b85e5c1aae1f57062b8295cd8666623213d545ee169a0956b0bdd1bacdf55417b8bf38219c169a62eb185e9beaaecf708a90bd49e70cc5d6176b185e974ec11660d7318eb9f1ec84f779eb044b5f1eeb9d64faaae3dc579c3e6e587b185e98bace2060b4d23758255ab0f70a5f0f479baec102a173736dd93eec169a0957219d9936a9f7762eb27e9879ac1ad65d3b0b1982ccc3c561f6b05d587a0cc116338d1d2a9cbaca2b56dbbae329f36cc5d617b90f35835ac2c660b330f1587dac17561e8330458ce34199e36a304e75baeef17608a90bd49e70cc5d61e6b0bb5974ec2c6608b30519835cc63ae64baa15dc22241bc6095b04238d904105a0c2d05b6592eef3d67d3b044b5e2ee163e1fbf2b9d82adc1aae0d7f05a69774c6d464fd32ec985f7ce1d65e6aab9dd636cf876563b259d834dcba767102a59dd24ec169a0d3f04ab90ceeac267d3b97f69beaaba770aed04f1879ac1ad616330599878ac3ed60bab3ff185a0a927762eb27e9835ac16660bab0f419764c14ae0d3f38759456aac775c653175835ac16660bab0f419764c14ae0d37069f89bf43dbd7c3b8b5a9b62cd8666b6b040d8216ce9b65c6531758d54c3cd60d6b05b5858cc166617330519878ac17561f4b0b4187a0c10067cdb0b9b9cf6c17be7cb104ab5cf6eddb662db32ed90f4c128a75db137e94c542f5d75db862b95c54132d65db84f2877943fca08330fe98d8043e4e0aa70bf58786c12760b5b2b6d5bb6ee1d60c5714988dcd2adb70c010b8482c24c9823893165f831041b920a411f9158b6e19ee36a3044b5f36e125e0dd70f4b8da8c3e5d74db8b9b9e36c2cad64db865b8255cf1b779eb28ad5636e176e1f570fbf82d34bba64fd31b519c3ac187e5d932f3553d6e3d061f7d067e9868c2d7d475b86f182c2440aa179b042d831b43bd6081b0b898596ca9455d5b860085bb4116a6e230f9a5556e507a22d6b2adc30042dda2fdd0fee85f7410aa279f0b265456e8dd65e6ab0adc20ec7ca1415b8f228251416de0daf0fa19e96c3e461e19131e83012f4b70aed202d9916ce8b617f30ff9858cc12661e2b05458347415d20b78ba2dc36642c3272c8b22dc2bb414661f330b19822cc2fe609ab0b958d8b41731405b97f682984146654490b198322c16f1579b8f96833b42f0e1deb0b239e0cad737178b0425858cc16660a330f398202ce3a55d9bbf0183002db370aed04f182efcf936098306c18304c3c2e08770af685f8c2fa60c450bb1879ac12d60d6b0b19824cc16660a3305b982aac17660bab0f4187bf411ae3a5517f6974caf93709e70b9b82bb413c6591b063e829f42dfe09ed0bf68320cdb164a2304d5836ac17561fab040d858cc12660b33045985bec14660b730ef9857cc3ce6080b0fd99e0cc188a167f328d9d46cb4961756ba8dce6c4199a71d2b28dc5d5c74aa794933515646e11120de3290d820b419da0847040d9c4cc2fa60c45390d822bcd6d617b906ab8373cbcd616e11d2a9f6cae43746eb06ab5486ed8666d8b26c59288c10366bc305cd8216c11f616fb3c1991fac617a17d306229006c95d646eb0f2b5006e18025a4b044b8795c16121709317582d34dbd547eb8be99e7ac188a5e6b06008795c671a0897058485c249bd66debbf018255a9bd765fd05a687a0c15fa08fd21705e7ae148a6b6b1cd899bac3cae4aeb0666879ac2ed67cd30b19822cc146656eb86b99c74acdd716e137d551bae6d2230a12745992cc50c54aeb866698baae5d70ccd2e7598bae19c6094305a190b82b9d71e6b06b599dac2c660b330b98834c414660bb310768cd443da170eb902f8238c3cd6176b33b5858cc11660a3306b99864ca385676b8f358a6a4f6d7163305198cd42d6d70aed04f182dcc2ee61f730679858cc12660b330459832ac13561e6b0f55834ac2dd616830f419822cbbc61efd068e8224cd0315e6bb8358bfb4e5160a330f19834cc3e661633049982ccc11660cab04d5879ac3d560ceb0b9589b5459ea16830f419822c13c60c452ef188cfcf6c61efcb835d3eac3d7a6fab052785a7c2ffe66aab7d5c5f4ccf554fab8efb85f4c3d7a67ab862297eccc2563a5504e887b449b5609ab05d5858cc16660a33040597aaa9b570aed0b4187a0c91c62b2d2f5585fcc181616330b99878ac2d560b6b2ef183472bd57080119808c9fced570d410f1082602cd5740ab2d1582cfc3e7e17d30f5e83114c2565fb31d2a93eccf59645a304778791487a636010b938229c154e) (ReplayFast.packedGroup 6 0x76ab0f68579de3dfa1e82b73bc2bb413c672b70f42909dc13060d83043b8235c17ee0bb904d49e35c3ec5427786dc9aedc2dee0dbf0b9b901dc172e53c72eab9889c7d2e71a734d39d69c1b2e164504cb501de135208f50b708347c9f6f53c734b39889c8fce26953ddbd470cddce1608b5dbc2bb413c645b7063e829f41b6e17570efb8320c896e09a904d58b224e06d45b7a0db87f5c172e0b7704d49c6decbae178b3db59bf5a836f1737235b8225ca78e4eb7b1138d54c8fce4fd33ebd51ade2fa6617b2d5bd889c5fd96ab7a0999288cd78572b7aceb85dd4ce6e1737225b9d2dc172e16e105bb5d2de816e08d70b7082fda896f0aed04f1831f414fa17570efb82ee4c04e3350a05bc595c177216f719a887b84ac265737ae588277ace6f0db90b9b9acdc2f7e6536b59bc2bb413c60c7d053e85d5c3bee0c8304d4826ac2c660a3304229c0daca6f3837251b514de14661f330b19822cc1a9609ab0b959b9c2c26f09e32b09968dc2c6609b304d59574c3d060cf336d1833f475e15a3785b987dacd8cd4a378b2b85bdc135248370b7a8347ca8ce1633051982dcc3c561f6b381b89b545a427c6704ef520de1a3e53d6b81bc2eac3f560b330459879cc3f664bd6b7ebc5e2c10960c4b0b1982ccc2e660a330f3985ecc97af0a09336b85822a7af54670b19828cc16e61f6b136a9b19c3c7d75d78b0f94b4c3c3d65d78f848278c3e8a281cacebc7a3c1a3e6ad6a4ebc251c124e6b22a8ebc2bb41a3a795304ee8ba52bdaf0aed046e87b7485861682ab6bdae6c19c966d78400827443da209411d425ab5e2e6e52d6a56bc29148fce0808a96bce0dc89ad62d78b3d8211c70c208ed04448378cdba638e10b698b54a89af17bf3fab5e35e3cd60b6b0bb5858cc2e6608b305198302cadd57f5786df98d5c2ded6f5785a09324a9eaf08f52ec993f4c426a5356a3abc2dcc3ee61633059985fcc1a566da6a9abce954aba56357baab85f4c1b725d57b11390f0adaaf17d32e9d98baaeaaf0db904008300415da09e32f0b8280414826197042b85f4c4d2a79c723f387a5c3cae4b23040d87fac3d760c41282b8e6c416e61f730679858cc166608b304d5821ac3cd60d2b0b758338c11c62e4b0f098d75c2ca67bc704615415e15da09e30b04828243c6208712acb82dcc3ee60cf30b1982ccc116609ab0435879ac1a5616eb06718238c5c961e131c148594cf78d55978f8487e2414e20d9704d282c642d0a1e2321638238ac32f09a9374b5065e3e121f8904888ecb2dd2f08010f8485f4c4d2a47e733a3858241412174104a0878c4d62e163305b98582c3c561f89042c85f2419a20db305d985ecc3f660933059985ccc1166090b06c5831ac1ad60c4b0fd58338c11c6345717258209477ce3828b58bc7c2413660cd10be487944d7921f88be8bc20043c560d2b0b9597b1c2c660b330459826cc2ce61f730f998282413021f09063899d9c3f115e17840082bb413c617d3134a9889c130247e72a0b8e6c416e61f730679858cc166608b304d5879ac1a5616eb1aa55505e3e1209e30b048282418e21e7138e99b31c2fe6080b0605825242c660b330b9982e2c10960b6b176951f9e2ce60d731c2b858cc1166176b06718ee5c580d43e785769d79c1ae63857045991f1aebcf1f0905768582414120d31063887e2416e616330f358dea411c60d1d046e886c2ddcf080138e985fcc10161633059982dcc17664ce733b385cc4bb4d52e7840087c241a42098106a090b4c19a14ce7840087c242c120a0925b3858cc14667d7b0ff98202c12660b33063982ecccece1f89065885f2412820cd0b3b3c20043e121e490f188ea1419a14b67840087c24136608730bf99f5ec17320d990f1985d041a420933065887acc191236acb4b3c20043e127b333dd39a99c2c120a09049882cc4d98e09811890828cc2f921fc90b19892b2d4cf167304b9858cc2e660a33060594c52f8cf2ccf34519464ad8cf09e32ae995f8c42695467840087c241366167304e887b442c120a090f24825042c4217c9189057e9e3d8616c3283153e9e180216ed058a85c54166a179ebdd3c5da41732369712d685fcc166216332c63828cc8b255da7b66382602db4f53a305765369e8d9616f6bad3c200415da54a7067482ba4ff860d98b4d3dca9c974549a7b3c185afae34f1e2b0695858cc166616730bf987dccfaf54ea7a5918206c3fd64ca2b353dd74c13bd46a784d582eac2c660b3305199af1ae54f17f30605858cc2e660b6b06718238c3e460b2316035529e18162bbb0b998350c57b958a785768278c2fe6080b0b1982ccc3c560bab17258895c1a394f27b0158f402ee4f1e5d188855c9e10021e2b0b95858cc116617f30f998ae42e64f5263059982eac19d63cf10671879ac16d616330b99878ac57e945278400879ac16d65e270b1985ccc13021e2b060587d2c8d8d5e278576879ac16d616330b99878ac18165bc7068e5689e13c60ce3047192f0c12864b82b113db09c15da1f331744893d2d84f0aed051987ccc2c6608b304d5879ac2e5608e306718b92c3d3a2df0b013d734c190540278bc38e4a43f0d5fc78b2d8356c3bd60a1b05fd877ec412147c78bb58a142f78f1e9d044156f1e12320d98b5e3c2dcc3ce6080b3ebd54f1e11ca26d50fb5833ac2c660b330b3985fcc1a6671d2b2e3daf0ce06545c78bde834d2f38f173114d497b1c15da0ce305a18250c1a3a28d7125457b1e3c560d2b0b1982ccc2ce61f73145451b1e10020aed14ca82e641b320d1d046082774186942c784008a6a42e823626b663c20043e120d210638836643f1232350bf95631e10020aed0b39825cc2c6617330519878ac1816098105cc8366411d25fc2b3a3c278cca8e7b3306718a5cc1a861e131b2b833ac2dd616330599822cc2ce60d3306799164aca8f1e6b0bb58df4c2c6608b30654828cc1ae62ed6b0a3df91c828f6c3318ea5f91e8f0e604718ea85ad410de1f4333c1879ac12d60d6b05b5858cc12660b330b99828cc3c560a8b04e5828ac1556)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x360127539766ccf497b5faa778274c3fca3601061985c9c114e0aa70ef58206c3c36179b067d87d1c3fd60b5b3f8f85dd42cae0bb9067a823d4c0be4fa70b9b836fc3d1e0c450bdf9197c1a3e5ab6a32fc347c94bd7a5f8b8492de490664deea52fd1f9cc44e545f2e2f9930490665e9eae2fc33dc1352269533a39eedaa8bf729f0ef892de4c9826d9324199efdce54e745b04375817e10c26e0f0f47820043e124b9f05e885f4417120db7043b9543cea3e0ad6a5cfd367c188a7e9f051f9a664cc460bf704d49e35a9b3f2d95041f826ac175666230b1982ccc3bee0c450519879cc101609a938e95fa7e9d3e09deaf4fc7dbcc41e17aea74fc7c2413c6662306229ca7c2e8a1f4505bb826a4adad729f8b7b826a49f6d629f84009e71c13027d1721f35b27e2dda78d705049c74c11c60ce3043885fcc3c4616330b4287dac2e3266832c535fc7e15da09e3268f8260c1b060c130509821dc2bda17e305b1879ac2c660a3305b98235c17723a5517f691dda9a3f17372a8f5d47e13524ad6aa8fc2bb413c65c1f063e829f42c260a4f046f87c0c13560bab0b1982ccc14660b7306b585d5c17723a553347820fc843e1df7331192de4c9826d42a10fc291466a27036ae0fc36e4cfde0d1f042b82a5ca03e0861240f9988cafde0896a40fc315c188a5112a80fddfbc96f2483336c98265c3cae1f8520035dfbe2dee57ef852293adacfdf79ef05878207ca7de0b7704d482914e36d53efbaf785c2496f2483336c99393c9bdf1631204e5d7be10c266230b0f83114d65d79efb4f783114c2f569ef84309563ce5de16e126779bbbcb49657372f355bbbe191e0cf725bc9930490666d930fb785ebc1bbe098520035cbbe180216ed058a85c5410be5f6f0bcf933be5c42786f1fb7553bedcee1df10bdf93c3c14be1e8f37b7523beb4966faab877d563cfadd50ef842f97dbcb4967f6f84309beaabedf16f538c55bdbeff5e0dbf06dc929bc2e6e766f068f8595cd6df7d6f2b9b52dbe10020a330b5982dcc832e0980beb7d584cd2de08e5136a87dac2dd616330459826cc19e655d2b4b7c278cc26e3a5505b9833ccdb4616330459826ac2dd635b6bb37c347cb4dd566f8f0c82014180a0ca30fb8569beae6e561320e9529be2faa165704f085cdca8de4537068f9d84c2eca0d853dd7551be3eca08e53d57961baf0df33ef150f561be11ca26d50fb5833ac2c660b33069999ebaff5f0db9291782184d25e165706229dabacf5f09b306a595abaf75f080105769fc2cea2647e32b578352c1696174b04658b9bc2c6609330599822cc3be61e2b0af982eac14161e83375787bb41b3a09990f1083462dd5f0aed183692002ed5f1737235755abe2c6a7577051a51abe2fa650aebd57c20043e1216893aeb8587c2d6a5c632ea792d3c2c660a3322bb9a53c10160a0b0599822cc176608cb04e882d042c6950afa197985ecd65e161f331199f4c3fd61e1f387a8206ce19e62d70bdc828bad65f0aed2e31914dcedc6452729e750cbe15da1e4504a290f3ccfa6617b05b7836bc2c3e72072e3192f3ad25f0aed04f1831f414fa161306db85d5ccd1e0c83041f826ac3f5667d30b19822cc3e7e0a3305b987ecca6ad522f85768278c919e1e850f229ef3c18fa0a7d0b09836dc13da17570af78320c13560dab05d587eac2c6609330599822cc14660b730af98202c3f667948bde7c595c2e6e0d1f235b52f3eedc6630f29e7c3474bdae08e2a1e7c7c2413c646b70ba287d14118a168904098787c16de0daf20ad9cb3c5fda0a610bb0828cc1a6616330599821cc1916178b0f3587dcc11620ce5047187c8cf99172cfb9039c33ce8b617f304058302c2c660b330b9985aac17560b6b0b418238cbdae1e02a467c347c8c9d70cfa067826ac59127806a067c7a0c2d061f7d19e0878acae4e16330588826cc2fe60ad1041c83662969f0cb304d985fcc1a9609d1175f83242ba9f28cd34a7828cc2c6617f306a582e64146a08e928eb5a53e1002457704c08202c14160b33045982ecc11962e7ca727c2e143f0a0b6f1e80836ba8c9f0aed04f19963ca09e0c7d053e836dc2eae083f06419178cf3c609ab0fd5858cc11660a3305b987ecc74aa4dfb36cd87cfaa09f173723c78315c8bc64ea73cf18795cd71e0a5706229b55a8f1f46b70bb287d94971d6b8f8b5a9646a971f0d850bc29d63cbb1e6c8b2d25979aabb1f17af0fb793c9c3dbd758fb09b9563eac262fecb2c7d9a3cb11e173706c285e142cae5a9320c78206cea21418fb6c5878fafd1f08890af58f77474b21deb069490de2cd1f0aed04f1831f414fa0db70bab8320c13560bab0fd58cd8c2c660b33045987d8416e6174b0fd98ebbc2c69588f8b9b8595c432209e130958e954ec265fb327d9951cc4da94f0f8bba90e1c10361feb05cd8216c11f616fb04a3836e4da1e1656b187c2dac8a4e173306058c55ada1f08f5067a8347c8a1d550f851b9988c126d450f8b9b9443c188a0dbf17f685f4cc44d510fa10787a143c8a094506df9a83adc1f0c010b7685c0c162a17150b8e87c748b8e179eb507c5f4c19de086f31139883ee54e745aa107c297c3d1e6c0eae07c7a44e01d6c0f86df99a9cd01e0d330599833ac4daa0c4531135a03ec01e662304ef5c03e2d5a1e2504e45803e2e120b0927f192fdc188a17d335fb90bdcaa2254a73b8a5efde15de61470b775afdee54e5b62a5fbc5bb4188a17d336fb85a74153a74f73c7b5b7de100269f71040827c4aa220a4104c09789c934d69f784f194bdcd34672a706cc9b69c3c321e2b0495923dc2c66093305f1826ac3cd61eab0f018338c11260882a97bc8374103242f78fb793a9cbb360aef3f2385afae9ef0c011040837045fba09debc7bdcc9cd34672a721d1523de15da0d1d0f15834ac2c660b330655826ac19d61efd136a8d3bc110547778f35825ac1ad61633049982ccc14660b73055582ecc175655d32e99979daeaef080104e89bd5c3da14577840082e641b32617705d982ccc2e966862b0bbc200413a2) (ReplayFast.packedGroup 6 0x622750c06c0861b721e8f42e087cdd5f81a021866691f9cc44e080121e19c69cf38ef1c104c06bf0613cea4810454828543dca17e50bd48d9048576165b06ad8206c3bd60a1b0f5d85bec128e0bfb0efd972fd07820db716ca877dc2cfe0ccd235360f073b82173749c0b2e05ef019dc18b8b8225c3caecb01066687a5c8fce622738e990f0ce54e6c9f06cb6170610c209e706df85cdd538199c18bd49b0cccc45a9c1e960a6b043e2efec0f8e0dd79c2d520ca91cd89b31c16e624890b1989b43fd8308016360822a42f521e57044b83334f38e47e73113828242c12098106989b31b8d837b5f3619b8604112e0ccd0f2b66b063e6ed5415960822a41352a98124776cb0767029380e960c2fd43e5a17950f9b830041bc6d5414ba0828543dca08150bd482ea46c8242bb044b8596c3cb60d5b05ad97f1c10361deb0bf58286c3c360cc10ff585c6c17f61787049d877ec154e0c4104c882db4156a0ca10f9088b5c2bfa16d90b8985ce418da1e9704ab87d345cad9741844485bb470c27b5f36198206dc30216fb05838225c3e9a095755208d80475421727065382a9c14da1deb050d8786c2eb60bfb0563877ec16b60ab5052488b5db4820974eaa0f1504115293815ca0985eb8a83617b54c0826a5728308890b7682afc3e5a179552208e184f6be6c33040d87d342df60b070b5faa9046c023aa10b938329c154e0a6d0ef58286c3c36175b05fd82b1c3bf60b5b055a90944149222d76d20c2324e6625c0f3b936a906180208890b768378c19da229f0bc39009c3bd60cc10b2d85c9c188208a10550834d410ba3e190536831b41492171304648364ce661a44186008378c142a0ba91b208596c1ab60b5b2fe3877ac14361e1b066085c6c17f617870efd82a9c13220b6d055a88b5c9f6e15fd0fa685c4c18da16befbc0e9204142a3641215d8596c1ab6081b0ef58286c2df6094705fd877ecb97e0abee5c0c33356702622719a86ce06199a6227314f64e062bce0c010b76b66055b020b150b8a823dc2f52758f28776b6074b026b6f0b7a82185730217a952409d63c151da5818b7b85ea4d27e086130bd6e606eb1e0af6ecc0c5dd411ea59f354c0c5bdc14bed1810547b12054901d181b61987a3dc303662352406860647a61e6b04b5835ac16d63a550b19824cc166617330b59877cc1b961e2b05598272c17660c0b6a40aaa03f5039a810fe68273417bd9a81867b87b3413edaa81840082bb45fda327f36d38cfd417324f572973b320414025e270f10be2041686179d19b7833439903080104c088fd496ddb4818fe685bdba9032fed7440652063d7a0c455240f1404f6bdc481a0a39988b09030c333a397e2061002098106488788419a1e881840082bb466020d99047487da4ff85d0818b109728b21030801604087c234103081b058d702063f120c910be482504b945df0199a89574b3e030c010b7682c542e2a0d5f066f8217cbede179ecb80c5a3c137a0c456d8071c06b4967f6f2f357ec062dea35d5069a76c0613cef300cd80c206c118e17bcd580c241cac65cb018be9833345cadf3018b9b8347c2f7e09df06df8595c13c20cf530bd7f40615da0a331ab78acb42c660add1b4a7340615da17f30405858cc16661e2b05d58b6541a39c5018f31836e41b7e1657488085dd42e6e17bf2b9bb44045fda0d1f30bd744061a3e5612c880c7c2413c61fff333f877c4b17e1fe50f22825142e6ee00105fa92c8c103616fb04a39e0cced7e597f0fa282314133e168904c48204c16de0daf0f0fb5004e40e745b386785fcc10160c0b0b1982ccc2e66168b0b5582eac3f96168305668780c11461e190602750065fda17610530828cc3c660d330b19824cc16660873064585e2c14e61e8b0fb9822c4cbae566f3e6478006bafe08f521c38206c3fd6099b042d85bec2c0e088704a3857d41a3e17bf040087c24c5fe5ba5221f82bbc10fe0c6f043882dc4114617710484858c483fe720723ab826043f120a410b2487ec283ff1fff17f685d843ea208d105198c4842c660dc50579830ac3cd61f490bb18350c165962ff860082bb42dda5d5b18ea821bc9b4e0abf32ad82a742d3a1f952fb785b5418820a4123bf8bfb414661f330b19822cc3cd6172b11d99b28a8eff080105769c81ce8b609810bf99789c2c666ca30f1588ecabaff1f0904f1965fc2e8a1f4504628267c82b6171eacbfda4fcd3320bef0f35835ac16d61633059985ccc14660b7305d98302cb345667f840087c24bf7e0bd10be882e2410ee0b010f4482b5c135216e1066685fc4116e16730f399dafc2c660b332fd985acc3c561f6b05d587b44ff7f2d210f2857efeeb7e0b7704d485b84199a65d70b8f85e2c10960c4b3b5f858cc1666173305198202c2f666dbf926f985dc173175bf85768278cfd7e15ed0bf19a66417ee09a90b70833348eee76bf0f3f5fafe897e16f70b70985eced7f4cbf1b0085c9c114e0ca70ef58206c14360cfb05fd8251c3bf631d52e5fc2ad42f2a555aa65fd2c8c103616fb2bcd8c752897f16f7066682afab17f1df13b6f99b7ca67e165b0f2d82d6c3bd617eb0f0d85e6c19f60d9b0fbd82a9c2e120b091b0093a9cbb367ba4a99fc2224cc7e4ea7329f85c7c169a1f1f25bc8ac7c8eb5653f8bdf9c4fc10364387349fd85ec9dbe2fecb89fc2e6c10b608fb0b7d9a0cc2e120b0924199766c10e2443eb31fc30546c0260470b938229c96f21deb040d85e6cd0666d9305849e97c10e2443f0f3f82d3411fd443f85768278cb7be2fed2dd2821fc18de0aef27599d16c114617f30605858cc2e66168b0f1582dace3bd5bdf85768278c14661e33069987ccc2c6609330599822cc3cd61e8b067585cacb74a087f063782bbc114671df8bb18350c2e861e13068e832943c321e04a76fd584ca2b576df8ff59f64cfd1d66df84449e37cd9be179b042d8b1043bd6081b0b938d8049d4e513333d25b37e2e120b09149f99e949d4e7d9336c95e37e2cb61e5b05ad877ac2fd61e1b0bcd833ec1b361f7b055385c241612)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1fff0bbab7d841ba20c6704eb830dc2c6e09b70bdb829dc2dea1f1769d082cdbbec30db9068fa3d8464d2cf618433b15831ec30aed04f187ffd16c21e1d048e8304c3c2e0d1706cf877fc2fa68d6105fb826a4148ae960c5b0c5a3d6ac209e7062f87ffd06c20db77b50857fb06c31fff7ab0820dc3d6e16f50be9834dd8f428d618bd4a5203eac3b66119346d5863ffe1fe1053382b9ded420c16e2b0c325c3f2e1fa70b8b8235c2eaeb660f4b0c20043e12816105e885f441b120877058087a242e2ea6a1056b605873cc21e1705fbb698411ad9e61840087c256cc208110608b9e843f4db6618f5fb5986163ee660cb30c7af54041e6618be9a1985ed421656c330e698413be16576d30c26a597419a61da30822a4142a17e50bd4a5e846c82d7a1067b82d6c10361e1b04a3bce84154e0af75a90bc485ab42bda10430999254741b461cc30a9c8570c294810b7ba120589021ebd63806e187290293a1052b66187fe4209df4a40bfe843fd62e0b040d8229c6c024b230f5e9ed7ca2f61e56ffd0d988c112dbfa1847a883d413561fab0b19822cc14660b730fd9b7c03af430a15215d65e862f520896f3d0c599c4ada3f1ee3d0c20043e12ff2105e885f4416021e89735082b5b974308450b70b7683e7431df70fbbbfc83a7430bb97f9064e862dea99c1044b68e87fe4279f30bbaa96842dedbda184a3b5a83bb4317bf7f90bd6842eea1e6378908c753eb435fb32159a4a83ab430d4524eba82847bbda5a185a29374b8b430aed04f1831f414fa08df04f685fb43e7e17d3739087af41106083f6680826ac175616f55810858cc1666094d0fe6828cc16e61e733ebd877dbed43573706dfbfc83ad4349d736e18f77bcd4309a95350c21142dc25fb32e5187b442ce61e730b1982ccc2d661e2b0fb582eac59ea7fbec950c7c257e4216e12fd9827443da24fb32a3989b55f1422cf50f15834ac2c660b330659859cc3ee690811120879248c65f8a1840087c24c256fd0136df85fcc3fe60c0b0b19824cc2e660ab304b9a1c83414316ed2fd38378b014317d34a407fc8611eabf21cd908b3d43c560d2b0b95858cc166608b304d987dcc3e666dfaf390c5f554e4309df06dca5c030e439081064487925a1024b6ecd90c23d4e1ddeb21fe9087d34f1ae47e731138338c11c671d3069185c8c2fe6163316037f48673621f4d05b9858cc3cd60ce304718348c2e46320ada90c2c7d5c4289210bf290aec10361feb0b7d8251c124e6fc3381982cf42fa6f620c490ec485e24317d347106c48611120de3355b820b419da17870423877ac103615eb0b2385beccb8dae2184e9830cd1c431ebd7b10c7afc18be168f068f830042ddae821058a85c5419ce0a370f1b8287c11be16df05c085e042e3a1f1d7e10a7c049f4e0a15146a90aebf843c421047b829141b72a0210f2f87cb528420a15215da82042fc194218b819b62d3602fb00e210c77c42f520db9042b83115530250eef410c31142f7e0b1f581062086b44e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc7e184ffb07842fbdfbe18fff8291547c21fe70bc78357c15fe16ff04ff85f7d6cc20dcd4b30831fb47c30aed0fffa27842c3a0a170b4f8237c2ffe09ed0bf6857fc3d7a2d953411b340413560bab0b1982ccc14660b730f39b1684ea36bfa11eebb3d8313c3168f193487af413ceaee104a6a87863f7eeee0e0f0c7f9c156e089f0fff85add8dc20afef770c297d6cc1aee1a9e38c9a43f7ea7210beab9b8414bed660f370e5985d64221d6e370c57dc3f9ab660fd70c7efdd1c20d1f05768278c3ffecce10f0e8247418261e17068b821dc14ee0d9f0eff836e5014208a90bd482fdd974208d6e670c36fc2fa60db90af38279c64d21f375c7085a3c18be173743306e386106e0d0f060fad983d1c3) (ReplayFast.packedGroup 2 0x1a3e1e8f06dc85efc1b7e1ebd0af385a3c2e6e09e7062285f4c3cc60c5f73908297db02216b70f7fbef858fc1d8118f9b8277d1022eb2105dfa40431023326905dfbef85f502a1e0c808cc9a43d7a16ed06f1ad205ddc2fae10fc18310c2fee6623066b857adfe42a7e10ef5832fd5602097ed3f0c2d351041))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 113, 121, 144, 168, 193, 206] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h78, h90, h113, h121, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b56 b60 b72 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1bec1ffd07fe81ff06ff60bfc03ed0ef680ff037b70efe02f6837f433d813db00f602fe83bb06bb782bb067f419da09fc04ed863b003b403f83edb83db01db436da0b6c036d875b035b43df80adbe196c096d0f36839b019b61a6c0efd0536809b071b706360236821b400d83f5b07d603d681bf06eb782eb036b435fa19ac09ad82bf006b41d580d5b86ab02ab4055a1cac0cad80bf073f40958015bf0f96079682cb406583a5b06960296864b419f8125b804b078b40c5a04fc0a2d870b020b400583f9bc1f980f9a1bcd05e60ee6c1b98339a09cc01cdc3d981d9a06cd0d660566c31f8059a0ccc00cdf0fa607a681d343698169b01a606a6823f003f702a604a6869341498049b06260226821307df783df03e340efa078c1b7d82df00e343b181b1b806307a341d1a037c068d86a302a343af8051bf8323012343e1a0f0c1b0d835f02c34061a1d0c057dc1a180a1a190d04860086c3c181c1a060c1a0de0a0c020d0e06865f025f60c0c017d02060406e000c1ff507fa81fd06fd60bf403f50efa06faf817d067d43cfa09f401f587bd03bd40dea0e7c1af5c05e839ea067d067a027ac31e834fa08f40a7de00f4027d07ba871f06dd60b740c7d01ba0ebae0d7405750cba805d079d60e7406750d3a053afc04e818ea0475043a003ac3f681f6a07b50dda05dae03b4047d0eda836d066d609b401b50f5a075af043e035a82ad40568396b065a003e812d07ef7045a005a87cd41f780f7b0dde079a81cd02ef7c1a680a6a1935049a009ac3c681c6a06341a35c0778146a02350e1a061ac0868106a00341fd5e0fd407d50dea876f02f5603d41dd506ea02eae19d409d500ea87b503b561ad40ad5016a0e6aff066a026a8235401a83eab07aa03aa86d5416a806ab8755036f41aaa055419558055079541ca80cabc14a804aa1c55062a042ac00a83f2a0f9405bdc0f28372a0b9501ca0ecac1b280b2a19940195f0f4a034a86a541528052b0e4a064a812541128012b87c503c540e2a1b140b1580c5034540a28322bc1228022a1e15070a030ac3428142a02140c15c3378082a081507f203f2c37c817ca1de409bdf806f037940bca19e409e5807907b941dca06e41ae5c15c805ca1ce506720272c31c801ca1ebc1f65e03640ebd02b28659025961e640e6503320d32e0a640265035e81190219600641fa507d202d2f866902694034a0ea406a586a902a940548394b802907c941e4a07241b2582c906af406480a4bc3248124a0abd0092015ec3c48397a0e241a25c1978097a0a2501120e12c1848084a08240025fc3f881f8a07c50de205e2c3b881b8a09c500e2045ee00bc1ec5076281b106b160ac402c50e620662f0f9e026283cf41188018b0fa207a281d106d1705a201a2875141a880a8b0ca204a2805103917c0c88348a02450e22039ec1888088a1b3c0845c00883f0a0f8503c205c2c07083b0a0b3c0d85e0584033d0e9e86610261601841e8507420342e1a840a8501428721032160d3c0485029e0042fc3e081e0a07050d820582c06083a0a0d050c9e0482e0e0406050d028281024f602041c0506020202f0402000287fe437f017f301fc06fc804f017e70cfc04fc807e43df01df30f1e017c873e033e7c09f031f20e3d031e0d1ec3af0147a0e780679c34f0047a0a790e1e061ec08780f721bb803b9e05b801b90f5c820f03ae606b81ab9001e0feee1f3807390d9c82ce00ce61d380d39029c07eeff864e024e402721e380e3981f706f7417ba1a380239c387018720439041c001cc3fb037b20bd803d9e1dd80dd902ec86760276601d81ed9076c036ce03dc1ddd066c8136063660ddc1f5907ac03acf82d600d641ab2055809598056039640cb20a580259c38b018b20459002c03ccc3730173205dc0399e0d98059904cc806607a660e980699054c0ceee1c980c99024c802607c660f1809dd058c018cfc3a301a3205190c8c048cc1c3004321c19060c020ce081800190ff483fa01fa61be80be90ef406f4f02f40cf4807743dd00dd30d74057480ba073a706740274863a43db801d30fb405b480da03b77c0db83ad20d690d6e02b4c15b832d202dc1cddc19b809ba18dd046e006ec3eb81eba0c680469e086800690fd483ea01ea61ba803a903ae0ed4e0da819a904d487aa03aa606a81aa905540154fe1b5c0b5d0e5480d7012a600a81f29079481ca06ca705940eae874a41a50325304940094878a03577838a0157434520a281c29830a06574105012bb800a03f24179203c81dc983720172433901393e01c8015d036486b200b261cc80cc902648232003270fa40da482d2406903a9306a40f2e8152065278252039740cba1e480e498192069241490049381120212400921f880f89869701e2414b83713f05c401c4876241b100b130cc404c487a241d103513809700a2439121c5c048982220022418b808bbc3e101e12085d0384002ec3f381a1205081909c121002121e0907040304c3410141202081c09f06040204800243fe01fe303f80df882fc00fc706f802f883e7433e013e300f80f7883bc01bc786bc02bc405e21cf0079d833c013c4373811e381dc02dc4173a1d700d71815c065c412e002e3fc3ce01ce21a710e380238c10e000e2039d0ece0dd8e03b01db106d88367026c61eb00eb1035802cef0cce04ce806740560396306580258822c002c70f98079886cc43d3806630e980698814c064c7c1c6034620a31074e034ec38601862043100180ee8e1a9c0dd1054e80a70174601d01ed107680368f0d6801688734419a0393b064e0468803406d4701a80ea8835440aa032a304a800a8879403947e02500c5102288214001461f900f9105c880e40764706c80cc882644093803230f48044e83a40027781a406a44152202901c918324012441120012387c403c440e221b10031183440144412200223e1e100e11030886840284602100c1102080408e00101fe107f081f806f860be01de106f002f0f0cf004f087b841dc00dc30d70057080b807c7702700c708238401c03ec307b0078e86d802d87f038e0d8e80d843ac01ac302b00cb0825841638063b83980198434c20a60026187180318408c010c3c3a381a3a051d0fd007d0c0f4037420ba003a1c3b401b42191d0cd004d0c03403d420ea006a1f048e0d5082a843940194302500450802807c8707900d90804740a401243071003108688028878108020843f820fc007c186f002f0407803b838370078741c3a09c001c1818707b043438143bf010e076081b043580383b0560016087304198009838230003043e820f40074186d002d0406803a83c1a800a8201410f200320c3480148202401c41c1880183a044104200020c3f001f0207800b81f06c00cc08260403001d03020e040e800701a070ff60d4082a040500390306400240822003fb7802007c041e0207001b0181fb02c0406003a03834001404320209001e0186800100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e4986768288c3e860cc31524c3a8c1a3a0a470755837ea58930a6d05b64d1261446172b055587cac1d560d4705238cbc25f130cfd041485e4416e93b8985ba83a8c63e21f3a91c4c8c2443c13d89847682ef41b220cd104a985d4c2e260d9304a5830ac1796388905fe87ff418ba22898fee8207279133e090f6f4b22671121ffc9a44c7f34179a0e769c44c308c3fc633c09844c5f0c17f21f789f84c38c43e112f0985ea8e3443e112709874982f4a76130b7106988b482661309e3053648c261d560c3a9e84c7eb41d452d0985118208c3f860c631484c5b8c1d45310987648392242130ead07514f8261cea0e169704c26242f520da907244e8263e560a5a9504ce1041511320984768308c1a7a0b3d04fe4d0262fd217989204c2a4c15653809845682d2250130ed30f844c0263e220cd09004c5c4c7fe308b305cc4bfc62e5a3af09bf8c7db44b420ea29df8c5db457e3086d05a44cfc61b120a23069282c9416920ea306f58a7c61756094698f8c7cac108d21f186de87c8a7de3268104394bbc618421f009b78c7c8c137a08949d78c2b34192a29709978c2d8c1d4522f18724830941cc92cf19a188399269e30801175087c0271e30eb904024a3c62e560aab0f9583aac3ef60a471bc049dc63f322e009db8cdf443e452b7185498cdc61566179891b8c2bac3dd61f2b0755836ec1376395094b8c99c44c8221e10755826ec2f762c709338c2bac3dd61f2b0755836ec13762c71847a8303268e3090d1998836ec550226409838c33b4192a172d1ed0825b43ef60cfb0f9583aac3f761efb061d87e341a3a175d0fea4a6c61b260bca98d8cc344179521b18fff834fa7d630a75055e8dac617aa26b1938887ff275630bb105a44aac618460b7d11e08be843e452cb18b8983b2a69632dd10f84492c610020b4104a087c2460a20cd09f98c22ac1956096a9b98c7cac19560e3b0b9d8b142666321e1048683aac2f752d318b89822ca6a6308010476835541a42081d0b848252c5c63171307694d8c610020e21059082f6254630b4904f28e78415d53c31869a836d2586308c907244d0c61bb20b989218c342c1b2609b30bcc4c0c62e260b129018cb7442e113fd18f80829c41c9137d18b89830aa4fa31f0104b8830c41c9133d18f918364c1a553dd184ac87e625ba3098905d4826a41c9139d184008398411c21f0090e8c20cc7da30a9305a54bb461ba60a9304f949b46107a16de9d68c20043f420d610f8048b463f5209750b7085c2417aa38d185e983a4c121530d186c985d4a41a30801064982acc6ea32c210f8049d461c5a0ec89da8c25d42dc22451102882f527aa3089905024b54612ea29509aa8c252c10392551841e8a54272a308f504064a5466e8226c11ae08f94612a617530b898364c12960c2b05e58fc8244a3081d1e28c5c4c12952c51869a82ed268a30a9306e9491463f5216e104ba8234260a33f9106e9481461c163f9185498354a5f230975070b4de462e260cf293c8c288c19fa29a095c8c21f416c53391855982e6247230eab0fb54f64619da175d05ae82f8a4b232f010744826e42ef2087090c8c288c15d60deb0f9582eac19b61f7b04a3827943eda176d06568ef8249230d8906548af8413ca0cad0f6d87db4175616fa9388c372c15260e0a9588c2074157a1ffc9188c5e647a231ffd055982a4c1b952511869a85ed272230d13065f4a44655020b489888c362414461eeb0b6d833ec148e21e105a485db419520c6d04f28358c1d4524119a108326a702316db04f24a0461baa301185cc880461a160d9304d94bf861bc609e49bf0c7db470c20bb49df0c378c1d452be186c48288c18da0ca9075182794108e39e18f958336a53c30eab067d4c78618da0ea290f0c33ec148e36010fb64db8619da0dfb05c38347465c317c30bae8208a79c30d130600833b43eda1f7b047d833ec3e560cab075587bec17760b87041185f0c2eba0d1d0ff2830541019256184c4839941c520e0898b0c2dd43ed921618400826243e020e490710836a411a12a61862682c544441226184008334411a20e110b878a18270c334210b9d4a1863e7e2aa1175087b5c6b812fa185a582a4c1c5527a186c48288c15d60c1b04238ac827b431ee51b00835b44b4308471cd0c7cac3ef529a18431829f263430d87065582eea7d4309a307514ba8611da0c2305898b2844d812aa184768308c2fa637411650c5c4c1a7a0b3d11804e28619da0a9d05ce8208a41430a250bec4fc866b0224209790c362414460aad06568ac8616920ea30f788229415512d2184008d0041311252185498324a724309530ba985c4c1b26094b061582f2c6b021f3f1e104a88610020c611b40488862eaa09d49e10c5c3c48412c21870c82e6268430cab047d4908611da0c2317e082cf447823d810f914bf0611da0c2306fe85ff41a7a33c1840987c8a478308ed061182cf46c8135c184008262461821f0105288318411a23c410bd4839224d8308ed061182c4c192609930b8982a4c1b260ecb071587d2c528130c184c485d8468823c4107244dd0611da0c230be9820cc1866171305498364c1d960b4b06958a5066b021f2304098f6042ffa364186be820724c830d890634839a41691324184c48ee0418453c4186d48394411a134418bd48224419a1384185b587dac3e560eab0423833ec6f0336010bb649e061b060d1c9dc0c2c8c1c912b8184c48308c14921f229ec0c204c197a1ffc9ac0c7f8c16fa17fc9cc0c2a241d120df110c0c26c417013e818bb087c5417a936818bb087c024d03089304e54ea063f3217d89540c7cac15d53281840e88a063e023c818fa58364c1325348185e487db249031f2b075585cac3ed6208185c0837c415112f01860082aac3ed60b8104f882a2266031f2b0b9548c061d960dfc9e80c3514120a0e649a80c300415561f6b054483a2413e23e01875882e025c030b3905ec4d80660020a229300c30041556179b062d82e0413720eb105bc4d0063e020e49064982a4c1065300185098244c1d45) (ReplayFast.packedGroup 6 0x179b072d83ae43ff12de587518229413c925e594888336a73cb0e39041c82b7411f921e586c4886441692172512488971275cb0c230639830ac574922e5861587c8a79cb0c2b165885ff269cb3ba50615493963ffa3ef1046c4a39617c60ea29872c224c13a520e5851182dac3ed61f2b07558306c108e16db05548279418da356584e283a8a4acb0ecb0ffe4e596148e296590848878262cb0d890b9582aac3e560eab066d8878454cb1fc904f24c9961b120a230fe48371468cb3d0905b6491961d561eea9c32c22c417012865844985dca60cb0c0106d083a8412712fa5854985e8c13e60e649dd2c5c4c16e52ba58f918ce9616fa20a091d2c308c1cca23850bec4d69618020a89074482bc47c0131a586548362414461729045282a2416d61f6b0f9583aac108e0cfb1a52c3a8c3e5a0b6c9c52c20041d960dcb05e585c4c15260d93058985f4c1c161753141248c961b3a0d1c9e92c30ac1c56171305498302c192638249892c288411a1212587658372c2e260a9305898382c70492a25970482342644b094b0fa585c4c1b260c0b04c98e096544230a89412c7c0454422e091fe2c37541c4208d09be2ce2844f8b0c431b704ef161b123111075587dac15121f290b94897162eda09e514e2c5bec17561eda90e2c5ca413c93ec58676838d4758a0a9d068e4eb1619da08350fae838d2458b09890be98ae141ca20e489262c36242e560aab0f9583aac16d61f7b0f7583a245b321f6c95a2c5e7418f93345874488e4443c13d45851182bac2dd61f2b06558336c3ef608db04f285db41bc60ca49322c362414460aab147883aac3f5a1eeb05238878442120b489422c200419c224589022c200411da0de505f28247c3dc23c5895c2c36cc18e6277091c2c2df43e8a1f2296c2c8a642df1358584008218416c21f0094c2cdea462d1318596bc8b822430b09b905bc4fa161b220bbd114287ba462b2179905328f442450b08011ffc8334414ca1ffd076589fe41b95308585b587dac19d61f2b075582eac3df60847067d87e1c7bd13d058400820f462b23ff90668823441d2224050b89822cc17320d190f808b9e43e260e710fe28224c15e609f89202c200413120b130be9880164d921f009ffcc200412a60d5313fcc5c4c15260b1305598886247f3095306a985d4c2e260a9306c98252c18560ab305e58e22415c226f984768c5a42f323ac90bfe82e6459f31f1d1a7cc2574103924f9841287c8a71f3083b061d828ec3e560eab04d587bec108e0cfb0bc38f7a266f30e710fe285be27af3083d04ea4b5e62fa608330b8982a4c11660b4b18b485e627cf30dbd046c4b9e610021f0116908dfa416252a7984a887d242ea1227984008262468821f490f80835c41c112879914c8d6e42e2608b305cc82bf462d20d4b05a58224c15260a7305d98ea026b730db30639839cc105629190fcc832e42ee217d90f7c835f416fa0942995cc38ac711122b984a982d4c2e260e930615837cc71120e64985cccce4131120b984c487e4c12a61ef30ba88399415920b90999cc2b243e920e651768838226a73174905a4494e612a217509c9cc23b416260c9304c985c4c15260d93045983b2c1c561f4b0bcc8e2245873081d0f8e87ff24873080104768ab6419a20a910f808bf6616260c9304c985c4c15260d930765838ac3e96388915884976619b616db0f6d87cac1d560bab0f7d8211c170e16fb1ef44ab6611da09531d6485c4c157a35509a6cc200411da0c2306f6834f4167a0dfd07658372c1796171305498364c16260ab30ba98d5663e02179907208334252b30b3d06fe4c5663dd20c911ea485e625cb30ced06d58d66417560a3d061e8896617f60d1c9e2cc20f412ea301104ea4916612c21f009c2cc9a647731285984c482e644a3208b3073885c4c2fa60e489dccc23b418460a03048187be27b33081905bc4b66617920b489accc5cac155628f10f9583aac130e0a471684887826d33083d046b49a6640120cf29d4cc20f43ebd2a998f73822e413cd2299867982bcc2e26089304598352c62d20b98984cc20041ae20e710f808b48416260ba91ff44ac6616260c930b8982a4c1da6083310184946617322d31148cc39cc19e60cb90b7c4f86616921fad10844d8662e26178a930cc282413f13a1984c987c0254330b7106b8829ba44331f01068c82e6258330ed31e288e3a2483331691f3482ea46033094b1f348ffa62e260e3114044dfa62e260e9110a44efa616421f0095f4c7c244e120eb291f4c330c7aa13de9867682f343eda176d16848a7a6187a0a3d068e487a617060d1c9f74c7f341d620e889b74cb5a41c2d26e984c48e3a4475232e98be9820cc2e260a9304598324c6ed138e9876982f4c2e260e93058983acc6ed30b9913b4c200411da091916108207468121f0096b4c25d41cbd35698b8487c2412e23b0894b4c3af410393169847682f7445113e6984c48252c16961713054983b4c106623a89134c200411da0a610fb087c0469e2099305ee87f747f530d930fa5820726f530d930fa549ea63dd21f009dd4c34c42e2a2f0899d4c7c74103923a987248b74412e217089ad4c3b4c78a23ec89cd4c20043ffe0a9104a082904165a1ef49b54c23b43ffe0b7104aa85c242f5a1fa50b8685ff414ba0d429c54c2fbc1bde30a9840082f541baa25c90b8a8255445013b2984c4823b4162617d304a5830ac1c92388916148354c2ea63ac905498364c1c160bcb05ea837542ffa22298b8e8397410392c2984008262448a20cd10628828a43e020941052082f5471a209089de4c20f455422ea106fe8c6c46b812dc994a88a3247d9125c9847682f541baa0b15072a820727d9308ed0bee83774103926c9862883922759309530ba985c4c1b260c2b05e58b2226993098305b1493261a6a1fb49c64c5c4c2fa528c984a582d2c3e96171305498364c12a6083304c98d70266930ea311a4c3ab458913d4985598fe4419a13549868e8f6443f85394986598224c10e531498b898852612a60cd09f24cb2c42fa5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd89051182d2462223d350575886441d5617c30f9587dac18f61f7b074487db418c617f506d64d1f61b1223bd075589fb4179208ad074485dac19d60cab05d587c1c3f0e229491dec7dac110e0b8707448e4742f8539bd865582b6a537b0c0106768288c15561f6b044382e1c679a0b81074485f0c183a0a6310f64d2f61b12273d075587dac151217290f9482794538a0b6c939ec36242db60cfb04f2832a416d93d3d86c48af84787a0eab0fb58d8d41512172904f282b6c3db60cab05d5829ec2df60dad05b64f0f6144616db05238b792487b0d8905c387e1c1d560bab0b6d833ac62a937dd86768cf742f860c1d06214cf761b1233cd167683aac1d120bc913f64e77614460ea318eec211c4d3a0c469f6ec3624130e0b870fc387cac1d560bab0b9582bac1af60cfb067583a2415120bc9106ecf5b458913f5d860083a2415123d6d17768f9741d420a3891aec36242ed61f6b065583aac19360cfb0b6c85f2416d93e5d8600836841011365d871687e8a4cbb0d890744835e42f8609870f9585cac15d635a505a44e17618020d890f78837c416920aeb0f7587cac1d560b6b05558fba417013d9d86c482a2416d61f2b057583aec3f760b490fba821b41719369d84fa82db24d3b1f2b065587dec16f62c48914ec30041b120cdb056d85b6c3e560cab075585cac15d61f070fb582e1c1d120a890be1887b417020af105a4832c4723b0ab106214a47615120b6b0f9582e6c14b638f09b0ec3a2415120d8911b68bc02643b0a23045188d22783b39a10bb64b0761002262d1ac285c1419a20d99046883904480a0e910ff449fb6144616db067d8291c13ca3be105b64b7b610020ce105ea85d042f3129ed87448f5b4151121ed84d883ac418852eed860083624169208090458825ac652a0b809e76ca88477192ced867682dac19d61f2b05d587bec3f0e2dcc9fb6c33b42e560dab0f9582eac130e0bfb16e648db62de2362c9eb6c30041b120df11f16495b618020d8905118cab41aea2fad05c082bc41be20b491536c2f241b920b6d04f28b1b61bc60a6c9a36cbf8416d9246d9f5087c8a70db0ceb14d682eac187a1f870fe14beb61b120a23074482a24136208b105a485ca43e5209e505b68e6b61ac60dac94d6c33b416d60ceb0f9582eac3df61f87068e828f43f8532ad86c48c2144f993cad867685cac1b561f2b05d58261c17f629e90fe14fcb6170e33cd061e87f0a4e5b0c0106c48211c148e09470f9583aac17560b6b0555837ac1d120a891f16c2e043de2362d845882d224c5b358505cc4e8b61b120aeb15f889e82445b0d890b9582aac3e560eab05b587bac1d120a8905588bf363de20b489be6c37c4170127cd8744887841792311099e6c33b41bf60b8716e6c34743f860e9d0be14e7361a3a29cd8f9587bea639b172d064a87db43ef608fb0f95832ac1c76173b1e1848b363f521f509e66c5e0c1b6217c3074487e1c17560cea9866c7cac16d520cd8b7087ea412112f4d94f082db26e9b1f2d05b149d361c561f229da6c20045c1238a504a0833427a9b0c2306d182e8c3de9254d97c685ff2729b0b13064985c4c15260ecb195c87ff26c9b39a905c84993616260c930b8982a4c1d960e2b10264b13618160e0b0b8982a4c18560dcb1026ce2242ff93f8d9b4a83b2a5f1b08ed05ea888a41ba93b8d840082f544d1a094118a48252a5b1b081d04be87c8a4b1b0c9106688254c1aa6171305498252c1c16268d8400823b417aa0dd51f4082504103a0cd1072e85d4c536217fc9846c2004131208ed061187ea42dc232751c5287ff42ffa25f5180685c4c162616f304a5830ac76521f0105c4890342e3a3531040e8375412fa0e0b0f91838945f49240d84008ed44184222d09806c20041312095307698302c5eea08d1066887c241baa0929071087d245a4125f584768cbd417aa0dd50b8e839746a623175121c85c4c17e60894997ac302c1c16090b0b8982a4c1d260b131d948354c17a6227906684bdd613121f9304a983b4c3de60c0b066887c241cca0bd50bac87d243e6a0b9098bac200411da0b1304a587c04103a0d710b8e88b4264eb24b105ea8302c1c16171305498eca41aa63440983ac362419da0cfd0636822a46fca0c591cf24aed61c720c3904d0835427b6b0c01067682834181a1f9d175a820a41b820eb50fca4bad614460a6306628210a756b081d04be85ff2656b0b19040e48ad61b12363505a482bac1bd61f2b05d587dec128e1f6d0bb688954144527358b9685e5418192b3586f8829b2666b0ced1e1a8288a7a6b0d8904c38d0d45221253586768288c104617c30bae82c0c2dc60ec29b1ac300415561f6b054483a2415e221809e1ac340c160617c29a1ac3624170e1f87075582eac19f60ceb0bb687ca4151127d586008362419da0a23188883aac1cd61f6b058d8221c170e37c5054483a2415e21f290b7882ca410e2176d05e087dec11f61f2b065585c6c1d360847064d83a8c15b20a5911aa8ed562f861fc3074e8310a46ab0a2305a182b8c1932093892aace22472ab2d950f914a5561d8617c298aac8714151121559a4083a227cab0d8904e485f241d121f6d152aca7843ed532558742835da44ab1f2d0bfa83a8c2dc617c2922ac3b343f9a0b76942ac262418461ed5060585c4c2fa60d8b0615839243e461f71072185c325b2b09bd0ffe4d65618560e2b0b8982a4c18160c9314228c2a25d2b1f0506bb4da5660622844934ac31641d3609071cf24ca56195608aa914ac310c2f853c95948a83a5a592b0a9304198b742492b0c950b96836d2512b1f7b0fb64c2561b8a2814904aca11417d21798978ac37a43e0137158400826241da20dd1073c4cc563df61f2b0ffd4f456675209fc968ac262418461785055c4e45657d21798948ac200413120ed104e8834225c2b176d0fb6821b47c313a158400826241da20dd1063c4f0561446084704638a392482b264504368a3c2502b0ead05b14c056131217d306798cde41c9137e5851185b6c148e2be59ab28279267cb) (ReplayFast.packedGroup 6 0x85b070387c1c19f627ed0fc38296462860aad112189e4471052deb9d6583ab42e722aea9cf5c33b415123c131ce682daa7dd70da7062682e9a6dd72fd9047649bae155e0c4d06574abae4dc60a23042e8f04c2e1e3edd0638891cc57e6086304c18385c76d61f1f1e95895aa76d70c010461837c43f860b81061e8f8ac5855256b8f9f87b5c1802098906118ceac57560b850bc28289c1a5e08ef0b82835d4187a2bcb057787f0c17020a43066187f041b5e2b1304fc8de445a252bab91958eaaa67570c0105338c8241d5e0ecb06e585c142e260a9315e582c4c15660b810fe08bd2a75570ea704768c2ac6b0a09931ca68364c3e96081d055e87b7a61570c0115e587b7c115e0b810b8287f0448722b1318c248cae1aea0e5e9e95c30042daa2c2b1f1582e041be2312b851f831341c7d3e2b96e5836225c570bbf0626831fa4c57082f062687f3a545709df06268377a44570def062682fba58570c01067e82dd43e760abb0f95826ac2e560d7b057d82e04566a0b6c95e5c5cac4d3a08aa91e5c21fc189a09be96e5c5cac15561f2b075582dac13b60b3b049d83a2410aa09c912644eb2e14460ea314398291c78660eab17804d32e3e561f3b05ba4e32e122e0c4d068b4c32e123e0c9f062682a7a5e9708011ac287c041bd2179895a5c235c1bae0c4d0beb4f52e197e21b10b9c8f92a4a9726fd1cd1827941162310307444f92e611608b1074482dac2ed61f6b067587cac19560eab05d5835ec3df608470bf582d1c2db60cbb067d87e1c13ca310310c588e2e144608a3143182d0c4fda386d14c5c2ab463170cfd05ba4862e19da0a231745c3a8c1d5a2a8b11458347255170a831c5082d8a4517321d04618e1b45f11348b86768330c3f8608dd06024c22e1b120a231cd1831d466c63ff304518a18c1686229d1a3e8279419620b250f9283a2416d6176b0fb587cac19560eab0b8d82e6c12360c9b042d8381c4fda0a5904dc85f24155a3e431ecc4ffce4dc6085d1e09831c42e1e23f295f9c3a0c2f06287291f9c3a9c3e7e0a2317798bc0417e20eab0bbd833ec148e33489779cf0cc50e609a3059f8b3ca55e72e09160e8d6141a3234d89679c7b5c3dde08010600823b470e60de505f285f94175e22730461837c41702172b1e56888b43e56091f064f82dac130e1ed50744891cc141608310f818224c1d1616f49139ca24c1d12083105588ee4a48e732e106764e1ce646627b29439c288c7d860ea305588211c619a0e8893d9c30041b120a23067e8d2cc3f820b8110e985cac1556222d046187cac1d563ec31e5682dac13b60b3b0f9d8261c12760ead1f194d2ce18020d890511833f457a608c306f88d1f417020ead0b9582aac445a3cad0f9583aac16d609db059d87cec130e093b1f19c3a2410aa17c304e48218c49920b749919c34142e0a092e9e19c288c19620e8905b585dac3e560cab05cd8211c10b609b907518260c3ef12bd3871f821bc51260e8906588c74c53a639d39589822ba53a72e13070b4c74e6da60e5e90e9c300417023f3104044db4e131208ed0611835d4187a3edd0fe18290c5ca6171307658f14c3ffa1f1d040e8352c16960893054982bcc10160b8b0419838ac1c921f230fe282eb41bf2170d068c82d525ca709890be9833cc68a60e49068c87f141bf13c53870b8b44c3dbd345384c48308c2fa61ff306c5830ac1c921f2305d682d542e193b938400823b41bca0be50bf28327c153e2293048f830f47dba1fc304118290c3e060b0d0b7a8362c2e260a8a9149c308c3daa285506058b13411c63b709449c288c16d61f6b0f9583aac1af60847067d8cd2256270801047682fa41bd232809689c23b411660ecb0bcc87ff46b0a0abd1fd48264a5c2708010f708e4e45af217990f80880445a053c1386008288c15120b6b0fb5833ac3e560eab05d585cac1d761fbb06bd8211c19f61f8705c083a8c1d5a0b6d05368230c5dc617c3074187dd25dc708c3046a85e324dc70ced068e8d30c3df609fb06fd82fec1d5a1f2b065583aac17560b6b0fbd82dec3dd60dab0744883741511336386768307450c634c3054183ab462c63edd0be14c58e404638a105b18d1241a8e0b470ba387cac19560eab05758321c2ed6361d141183a2250c70d8905118228c67ba1ee30b71827942db61edb075582eac3ed616fb074482f2416d939a386008362419da0a231f2a89bf4498a09e505c08c40c1d120a89065882f2415620ea104f8837c443c21f6d075587dec11f60d1b06fd8221c1d0e1f2b065585c6c1d361f5b064d8b88c183a33cd0f7183b0a5c470ced0511834746dc20c1913e28218c3db208a3062c8d40c19ba32029411c2a247ada0ec29011c3004130e1f870f9582eac2e560c87067582e0415120df104f883b0a4b870c3d0fe187b74130e1f2b0bfd4fb0e19da0a2307518d30c108e0a47060e87cac1d56170713e24d30e18020a2307518211c188e0a470f95832ac1d560b6b054382aac5e0233cd05448df341d85354386e0831524a870a83051e8208a528716dd061a4c50e3ef2308904dc4f90e19da0a23067e85b6419b20e6315a24c90e4a9a1ffc9121c362419da0cfd075685f2460862b45066c4c10e1b120a23075685f241d4616d90f928296257070d750f6f4ce0e135a090c91c1c7e44135a082896c1c36241b920ec507448316416d61f2b0b8d4fa0e778a2d7c9741c21bc6a0208ae9341c288c19f60a4718f082db245070a23121e8d2f47a7a0c630be14e20e1b120a2305b687f24179208ad07568279446ba0c43075182064164a21849681cb82479d935038600827c41b420a3906524c40e14460b6b0fb58e1043e560eab06f18211c52c9320386008362419da0a23074482a2411620cb105e482ac417021f6d10f0827c43ef60eab0f95835ac110e0b8719e682bac1d361f5b0fe18df7416ba3f5d0451832924dfb0d890b6d87b6c1d560bab0fb585bec42a934fd86008cdf462223d350755839ac3ed629bd074489974110222b504384cdf61b120dc90fe48cd125afb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a4f86c485bc4124a2a309127c30041b120b49057585bac3e560cab0535825ac10e2088104044de3e137a1fa293c7ca19419653b8f99478288a571f0d8905118f23c74ee3cb705a482bac2dd60deb0f95832ac17560cdb0fbd82dec128e09e51947c7c944d6e34a49e47c362419da0a23067e8e03c3e52172905948983c7cee0b6d0fbd823ec3e560cab0b9585c6c1d36090706ad8d69418b2083905e2838e415ba08a3047e4983e19da0a23067e827947a7a0cdb045187cac2e3626949c07c30041b120ced0511833f416920aeb0b7587bac13d60deb0f95832ac1d5609ab05d5829ac1c361f9b066d831ec3ef6086b04b58266c11b60b7b068385e6c11360947062c895dc13ca09250f9289adc10120ea305b6822041d42350306318964411fa0c1d040c495de144609651a5b8caec66120b6c9f3bca6dc696e35a51980831ea74ef0a2306d88e1dc6c6a2bb707558358c16b60bc49c3bc362416920aeb0b7587cac1956095b0fbd82dec7b6d2bb786c487ca45e9a36349edbc288c1b620bc5045187cb4589129b785118358c696e0bc504bd82eac2eb526b796368288a756f1725183a82794696e0b6c9e5bcf4f43e5a34bc9a5bce6b4144524b786c4825242e92317b0ff18204c174a1fa506328ddec43620cbf1afd8951c658e0b3f121b884dc1cbe0ea7186b484de10020b010b8085cdc57021f970615838ac2e260a9305b982d2c77ad2437865883a2416d61f6b1b6b87cac1d560847065d8cb9a77af0d890476833b4742a37150f8182274103a085d068e8db5c1d1208b106e48cd8a6daf0b6b0bb587dac19d61f2b065583aac1756084705a3833ec3f0e2f66986bcac9c6ace0e8905b585dac3ed60ceb0f95832ac1d560bab0b9583a6c17360a5b075d8211c17760b47065d833ec3f0e08f517b387c0c65ce0eb90f9f8300419da0a23067e88c5c19ea08ad060683a0c1b060b6d13f683a8c1a3a096516c18ca1c13c6085d0fe18237418721ff905ba8c8ec2f2a0b810fe088f9c562e17130fa9822cc16e63f1706978379c4aa20cce9f8bc2004562609790bcc821042e612b17861587bbc7111231791f38879c582e388905b7837bc17de222b190b85c4c1626094b1422897ec402225c8990bc302c71521ee10bf34b05e100208ed0615838ac2e260a9304598302c19260b4b12fd8379417ca30cb0f6a48f9e100208ed061182da43ed217f705fb8d51c14f121e78611834bc165e0aaf065789bac6b2a1f229973c288c198a098314e34b39e1cf20b730bb985c4c11260b1304a5832cc4bf52f6786768288c48e617c3068e8ca1c71422f9b184a83a8a6acf0d890676820c411620cb105e482ac41b923363068e87bbc18460a231b5387c8c18560e2b0b8982a4c11660b730649825cc169608af1ad387c0c6dc22473075589fb411463edc9ad3c200411da0979073c82da45a2a0cf91ba3897ea6d4f08ed061187ffc18060e030481826bc177e2e2b073c87dcc11e60a9306c98292c13160af50b7a8385416592b2786c4833b414463cdb15ed8b09c11620cb105e482ac41b9233631dad83474118624731a3e8218c11463b6b1cf54b09e14460e8905b585dac3ed60ceb0f95832ac1d560bab0b9585fac168e0cbb067d87e1c64ca09e518e383ab4538f238b07514c71e18020a2305b689fb41bc62a8b156d8df3473d532c786c48288c3df609fb192d87cac19560b6b066d87dec16f62a6d07444dd1e100208ed06f282f9416de30cb054f88a4c175d35479a7287c8a4a8f0d75182387bec13f60dfb05fd87cac19560eab05d582dac19b60c7b0fbd82dec3dd60dab0744895b415113047938382dac2ed61f6b0475833ac70da1f2b065583aac13560bab06bd8211c2fd60ddb0b6d833ec14761f871943827944df608b112434ca1e1b120a230fe48371452120b6c9243c362414460bc906e482db44fda16e31b2d8c8724e0f0d89067683a24151208b105e482ac41b923363068e830f4540e1f2b04ed820ec130e0c5514a187f0a540f0c01051185cac15d60d7b1eb682e041b420ba113fd82db414da09e30b718970a4ff708fb067d832ac1d560ddb061d83154186935fb99be8952a4bf70801047688254508a081d05cc85e642e322f14937dc300419da0a2304b287b8c1d462543068e891cc2dba0c3d07418318c186a354304144ddee18ea397b10d84edee13060ea295bdc23b45e96262d1ac285c642f320be9040e4e5ee66fa254b065f4c5ee1b120a23121d825941b921fc90662837145b060e8905b585dac3ed60ceb0f95832ac1d560bab074d82e6c14b60ebb042385fac1bb60bbb0f83833ec3f0e0eb9075189aec144621b105b685b8c70da0cbe935dc7ffc45763265069f4caee576a0c00915dc23d4497621b0965dc7e746977099d0411492ee1446337d05b6831d42dc609e31d9d832fc4e773b5506764ecee19da22db0fe18b3b411ba0c390ffc85ce464760e17075387bbc3e7e0e5f0be782cfc2e1e1ed714a84c8ee139e0baf0ff38286464662044921dcf52c4eb60cbe941dc5b7c189a17be901dc288c108e31dd0f958336c3ef6346c95edc5b6c7eb60eab045887dac1d1135db8f9d832ec3e560eab0b9582bac3ed63d6d07444db6e18461f2315588f39255b7310307568be2245b70ab11eda4f36e108e272d0f95837c471b70b6b05444a36e132a0d1c986dc5c5c55e60e6e9fadc300419b624810b6d49d6e673621b09dadc3004130e1f870f9582eac2e560ceb10404956e1802172b075d87eec17021f7506f885e326cb70ced04618808c40b60d1c992dc7bec1bf60bfb0f9583aac17560b6b0f75836ac53d9205b85418c58c2f852f9b851187dac59da0eab0f718e04267370ced05118952c18ea3b1b045883a2416d6176b0fb5833ac3e560cab075582eac1af61efb042385fac168e0cbb067d87e1c47162e8a984dcb8ac445623cb1c658fbac5aa2262a9d8dc288c66c62deb04518a18c1686229d1a3e8279419621f2506f183a2416d6176b0fb5833ac3e560cab075582eac2e360b9b04238246c1936) (ReplayFast.packedGroup 6 0x6ac1382082072bc430c2306498dbac4c9a0a9304be89d328c4308ed05ea87b54508a36eb072e89932a44308ed06118302c1c162c4d0b8982a4c12960c2b06e587ff4157a09bd16c65a0864d060b48a410c7eb43e4a174305f15808611da0c23040e8397412fa36f104ea5df06137a313f0f9159f0612a60d530ba98eb242e260a9306c98252c1c160bcb12a65f706157a0cb4aee0c94fc1d116dc187428e47a9b83171306158e222ab830ebd04f4893928b83095306a985d4c2e260a9306c98252c15660bcb137c5fb0611da66c10ffe8dac41b960c9d15b859b0611da171d0f8e890c417a96ac1847698b041cba095d140858b0611da17fd16268372c1baa0a9306ae8ce42a9831f6d3260c917c2ed944c18bc185cb41b623ce105ca8d1c2e18316e9072285e644f1e0a78bfa0c200417321799068c89ea2ee8308ed07659290444a14741864282a14125d5b418676825341c9a17ff05df831fc47be518105619b50648e64d41846e9d5062f0633e4aaa0c23b4103a4a410ffe85ff41b7a494184c4823b41846081d04be82574173208b3055985c4c15260c2b04f987c8c1b0a0b8507325290610020ecb06e585c4c15260b13055982e642f32171913d455106100217410720822d2f0830ab31a0488342d0830ebd04f488c42e083080104a587d2c2e260d9304598302c13260b992bc0c37545bda3be8a3c0c7f0cf7034b81041156e063f867d81041152e0619da0a230ba18230c795d4381854183472fb030ced05118360c1d067581868e82d0c1d45658185b6821b43f5a0b4907518c9941d062b90a8c0c33b41bf60b870fe18208c11862780a740c2dc4695d768187658372c2e260a9304a582acc4bf56a8184c48252c16961713054987bcc10662dd111785b2061d8a09e4a640c38ac7da23168aa40c362414460dc50fe48dfc2b103173904f085ff44c9a7b00a840c21bc124a17cea040c21945ba23e490bfe5bc06132639d0a780c5dd42de97701841e8247aae0316f50f848c3941d157b0186e5887fc7e7d6b0184a6828fa96030a23045687db43ef608fb0f95832ac108e0b470751837141d062a8b1b705e40612961f4b0b898364c12a608b304c98a2fa8203396505115f8061312316905708252c1a960b4b0ba587d2c2e260893054983a4c1b260ed30f7985e2c15e6083306b98264c1cca0e49040087ffc1ce224af07048c7fc7dbe2d85072183464695e0d4c97ffc22cc15660eb30b8982a4c1d260e730679827cc17a63edf07328382463ff17b9065c487fe4812327e9f7fc5f4c106617130549822cc19260b4b173f48bfe1b120a2305a4821c41bd60bab04a383a8c1d061f2d04064bdfe130e1f870f9582eac2e560aeb06758a7b27aff0a7f0fbf87bdc79b636009cbfcab7c2e4a37e498bfc5e6c18b609b90bbc4b9fe11da25af133fc2e6474ff327f195a4a9fe3e520a6c993fc2004173234091f774b1fe158a2bbe9a3fc5f4c7fbe1713055e8959260ff0a230f75837ac1d560bab1b708251c76f52bbf86768288c64b63cdb1c2e83a8c1512098305b585dac19d61f2b065582eac1736085b0fc3826e410462473119285de2697f0d751c8f492fe1a9e08b905e74a2fe5c123f4e985fc2b3c11720c4e9f9fc23b41d960dcb0b8982a4c1626094b05598a114103a0b1905cc494fe1b123635055882d22627f1753156c8364c12fa0bcb0bfe498fe1002262d1ac28c4943e31223f84928e93c13ca0a8911c885b6a707f371f075587dac170e209e9fefc23b42fa608330b8982a4c1d960b4b1d5a48f7e158633cc9eefc7ea41c112ddf85118f36c445a38cf075187dac3e5a2f4c9f6fc209413f12edf8fb5830ec493d26df84dd85eec6ebd2adf86c48288c3dd60cfb052382d2442120b6c9c6fc2dac2ed61f2b065583aec1776375f847a838324ebf1f2105544ed7e1b122a0910f0821b41d5a0b4896afc23b418f2089d073c4e57e1d2e3e5f1b2f8857e3f4a2c1e9f2fc24242f4a0b089b2fc3b4c1ba60bd30b8982a4c1d26094b06e58242c6485245f86c48a7bc1445285f86768a07c1b563cad05d58330c44b1279f86008362470da3f2d1e5683aac15120e890f7582ac41362319f85a482bc417013e9f86768d6bc753e28db071a4ea7e18023ac51ad783654146a2c9f8faa82e02693f278f0bcc4927e503e0e89054482ac4769d209f874482ac445692f1f9ad78208a6e3f0d89051187bac19f60a4710f085db43e5a08ad10f74947e503e391f86c48c21471f23fef074482a241d561eeb067d887842eda0bc90f9482d22583f0a651c44830ac5c623c94940fc30041bc20be105c04ffbe1bf60b871bd74dfbe1b120a230f7d837ec3e560eab0fbd87bac148e21e10bb68a7be155a0cad10f7cc78416913eef868c87c025ddf0c230b918299c1c6e32091f248b74245df0801058985ccc18561f011c44834c43e12391504e98374c17a62c19044982a4c1d260e8b046587f2c1b960eb305cc834c4100208ed0500837a4681217410f7487c6412ba09fd0bfe8f534190617bd0b9a87bd250df3f091ab44c1be1bd20be91fd7c7c045f5f1719040e4debe19da35af1f968208c146a0e350b6e87e741a3935af94f4833b24b5f0801053087d843e0131af840087d2c60320d93053087d8474313aaf86768288c19861f431e57c347415060ea29a57c34c43e0124af8fd48eb442e1128af851188a0c1b5a08a306318ff3a6e5f0d891e9a8c4441d560aab073587dac1d0e0e89054488ad4639e0c0106c48288c69fa37cf0f788d6942de21f29043885db4138208fb06558356c5f9e08a305318ff3e48e60ec297e7c9f54178937cf86c48288c16920aeb0b7587cac19561f7b05bd85db41d1a16e305364c73e13ca3bc512f24fb3e182e0a75050b4db3e634a0d889367c2bac3dd61f2b075582dac1d120db104d88bc04125d38cf9cc083002519f26b704f24c33e4d060ac51a5e4fd3e1002262d1ac2834646ab13b4f8600836241362363505c082d2417420aeb041a87cac17ea289490a7c2c4c2fa60b33055985d4c61b5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99f06bf85dfc17be1f7706ba83a1412da1f7b32d8833ead81374092604c25a41aed7409b20483a9cefe1640986008362413020d8105e885f441a920b37065b85b5c132e0d7507428c214191177f184d38227c19da0a232cf8824741546083f0b7b835d4c7e30e85199a8261c170e1f2b075585cac19f6281f0fb682ab47a6959f1a3788203c103e16ef043b835d41d0a75b123309dbc4d4e20e4ebb78c22e41d9e66f1bd38936c28de30d7707428ae0cb9e16af1840085ff44c9a0dcb0f8082a4c1c823370ae78c300419da63710474833a415d20d8f05879a9c4f4e24db104fb8334411a20df70f888214411724771041c825943e4a5970a3b8c3a6c13361f2b065587dec2dd60c472a6058dc62e7e7750a1b8c23b42ffa1ffd04be8a5a29ae30e2b069582a4c1b260c93061990ec2b2e34fb110f25a5c612ee497187429dd42e2e30c2b0515838ac2e2608930549834cc11661f33064982d2c62d24650bd38c254c9b8245c0b538d11c471120c2b0715834ac2e260a9306c98254c19260c332a38c3344876208d0a238d170419a208d128388c5a4d0825540a838c2d2c3e960a9306c9820cc132643b0a7d8c2ab4a9021f6d1208833628f630c2b071585c4c152608b3064982d2c62d22b7aa1d8c200413120e910648880129b6369b104685d6c619b616db32d8c7cac1d56172b140f9acc2d36309891e20829449d62316919749fac669e2344107245bac65af20e48a758c200413120b4b0fa582a4c1b26083304c98392468821f00a958c252c16961f4b0b8982a4c1b260ed304198264c94c164b18668823441d220c9112025a2c6141e176f0bcf87e7c163e0c772ee892cc2be630d8905118228c195a2a7f05b659cc619da0a2306c183a0c54916b31861d8ffba96630d751bf79e744c0620eab061d99f42ba630a23041187f0c1d062908aa98c362414461fad043683a8c16920e83184a5c4c6172a080ca898c5cac15560dab1fb687cac1d560bab04c38291c17f67b80a318c5cb4192a080cad18c288c1c260c1307515c8c63eda3861043a588c61c8e1f2b04d582cec1a762510a618c200462d245c104a587d2c11a2171306c983b4c13262ef10704580c6155628f1075587bac148e245f10f05df46192a3ec518e659f4618020ced071a828d4152a0e95164f83472a7a30879073258f4618020c11044082042bba3281f06ba82aac1d5679d0aae8c36243dd66820a2e8c330c43d179d18f75833ec148e64c110f05c746fb024b81064f82934153d7ed184f0820f44d623d78a768c288c19f60a471a5259b4682023110a368c5f8c174a1fa506328299471120c2b0515838ac12561713044982a4c1d2609530769834cc11661fb30f8583b2c3e660c9305a585ecc2e160e5f0f8f975429ea309693ba8cb9644a3d57518fbd833ec3e560eab05759ad463ed66660a5a8c2004131208d1066882a4413222004aea8c24fcf4a21ed732a8898b41c2d65518400823b49ca217991ac2820843e020c410fc09794412327660af28c21643eb22a98a728c2a649a2227693f888aa628ca37f110bcc5e946d8a20bc704e38d6144c5a3d890bcc89da4fe217c5192d79314417316c5184f79d14298a353110bcc5d14688a21ed73228cd6141c2d4451847682e642f324d1121c892e44df220e85044282adc74fe0d6eb7c8c200442be53110f7b82a14190a0bb70bdb9ae461bd23eeea5c8df64415a227693f888239a872309692ec85f646ab225d9190af94c444ed27f11067355646181217cd38c890644126e27693f8887c5ae3231f3713b49fc44192d41918f6b89da4fe22081704f387b9c2dce0801047682a5c8922281f125b93244103a1719058c87c0417ce0de932485324664fe0be905f399246da220de6a248c5cac15560dab0f9583aac17560987052382fecf6217f118400823b419a23f4f15bd898fc1c820aed0ff45ec466b5e3cad04119f60497027460a988c20042e121f090490835043e016d118462888fa9a2308ed05de827a469f20dfca288c5fdc16de7e10ac88c7c7c2e1e7e10a488c28a412a1711184d883a22a223303107655844616d60deb33305f8462e721ed72b0887bbce2422844ab08dc384bcc24a1138909488485427920a508c2004131208ed061182e143f0a178904248388c124653e105ea837541a2a5be10b8983b2c3ffa17fd17c6839741a961f4b04498364c14e60acb04c985df46c621f00adf0c200411da0b1304a595682a7c30801047687ffc18160a0b07058342c2e26089305498364c19a60b0b06458362c1c96094b05998222c1d160c4b0fe58372c136609350bd6820743ffa17fd05de8397414ba095d05cc836643e0a0d050b828320c3fd20a01068a83504a88208f1069685c349e0170e18ff18204c3f4a63610f778200411da0c230f919c48418560e2b0b8982a4c18160b4b05ea9d6841ba96361847682bb4157a091505ea8302c1c160d0b0b8982a4c1b260b1304a58332c1b9609b306fe82e644ed2177caf30c24547d616e618f9c85b8472bd7661849a9f7041039666184e6977028cc30d89051182114188a09e4a530c5c243e12080104c4828c412623fd0ae30c7cb41d06090ca630d0e842e11746186c487bac3e360d9b0b6d839ec2ef60cfb05839de84bf420b490b928c1d2bf430d8904a483b14519d77a185118e5fc16da08a30f929b2041b596ba184008262416e227d0a9d0c32ec16ea371ea1d0c200413121f0907188eea47fa175a1868a95686103a0d550f805168610021f3938908a884dd425221379082f541baa0d152f50c38843e016ea185328e22418560d2b0b898364c12a60c0b0619833441baa099105488858285430801047682f541baa0915068a85c143e020b2106aa82074129617130699822cc1d960d990ffe82ef43fd16f21ba908b8242fa608330b8982a4c18160ecb05a58c90a96430a651c44830ac1c56171305498254c19262a2104685d486cf8208d0aa90c36241446172d32c05e4868c422845048a9848292437ec130905c486729a09bd2f105848611da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b3055985c4c152617d306a998f64bdb20d3127cc5ef6610020989049087c041c8249110ba858f66100209890f8485c24cdb2171305899b8a419660ab3044982a4c11a60d532f6c839243e620a29052085d42bdb3080104c487d2418622ef10ba859b661002098904a987d4c11666e290bcc82e643e260d4104908224c3e620e5305c48a9e2a9b3080104c494ac4d0b257590f8485c24146209313f5487c045a420b130514838a42e2620b8abacc3b4c17a61713074982c4c1d662b7aa5acc300419020a810b8f93b241d561fab061d85f8498b1755984c48308c154a1fc50412949641c91695998468d97c98c17159861192d44ef823ac8a0acc20041312095307698334411a21f090b8487d2414820c2105148b48294b30b8304c19d602a4b3365d0f91589661d960bcb0b898364c2ea664b0a62cc300419da1fe5040a820d41a3d78599f7f934a4a83168598b7485e64722a2d790459824c42e2646a90589929829f337ea90f805de6612960ab323cc59e661d0a0cbea3ccc99fc11d97b9985cc85e641a320b1915895ce6611865130a9ccc22cc1926439985a58dda2fb330ecb06e585c4c1526094b05598dda2cb330d8905a482bac2dd61eeb06f587cac19560eab05d582dac19b61f7b04cd82dec1bf636e104a382a24771e7d8104f28c19453795299b4209dd02c5330aab075599b4462221f2518b2532661d960dcb2a4cc5c4c15260b1304a582accd13325af1bb4522666e3e0eab05558bb7ac1337751072f5026619da0ac311ef85f0c3f861f5d1a4585e341d7217830fba56c6615420b80b58cc5f148a314b1985619806447bd531986c487bac2db60e7b05a49e4641a4a16f11bf287d0c52394519850c8e162f23308c5186782794796e243d1e9e83494114a7219163f82dac515e1f2b06435586694321798b30cc3b2c1b961713054982c4c92d14a19b5c882e62e4330d890544892dc84d14219ba349b1a2f8335a3104f2570667dfe4d2916e894ac4a8332e7f075983a4c17a64a60ac0cc28c43e116819a0e48d40290330cad15c85c0661d0a0c88a80cc9cd4170160198be182264ea817fe98676946042e86482105ae8cf32afd30ced0fd685d0c131a1fc30fae8cf3297d30ab104145cfa617a609b33e2858fa618020ced07608b2ec10a96de99c5089e446dc175e984c482c4c3e261713044987d4c11660ad305cc85e6458420a19048c833c456260b890f985dba62f621795048659ba61002094b0fa585c4c1b2608b304c98dd42a5d30ab70fe683a5a85d31771050c8b612b9d3511106fe5b3a61c8a16e90bcc8e5243eb164e98ff482bb43e3178e986e2820a2b1d31f7b1b98823ea91d3456928745c3a613c20e5ea874c262411da20d1160c82a4c106609f306e58b7442e121f0904b89ae841c920b1304c9823242e260d930732822cc3e960b990bcc824641bb23d14a2b4d01a41b4a0ba9354089ba292d317d306e982accdc51616985328e22418560e2b0b8982a4c1da608b306499f1428cd30ecb06e585c4c152617d306e9938a2a4d335af33e8589a6f8d22494a134c5ca416917c698b9d971a668421f6cb634cb06465d234b0ba34c252c16961713054983b4c106634b0b434c30ecdf914869a58082d22e0d3093106f48e452c0d30a752c88501a610020989160c85c243e12097106a0830c4dd6147a98400826248d521f090b84838c461327ea9117787c045a42171304c9838a411661ef307658364c1cca17990fa5835642e8a09e924a0827f2fd53080104c48248414e20b9907248e324116546a98400823b41da60bd30b8983a4c1626094b075987c042f320b9904f48bebae9530b13064985c4c15260ed30419938a2d153080104c48299471120c2b0715834ac2e260a9306c983b4c19260c330f8498ca42e115b2986c48288c119a2e14b994c2e04660217aab194c34c41c623fd0be94c25d41cea0a5eb694d3b2479114d29847682c4c1326171306c9822cc3e96179905cc82fa4656951298be282864474a22c4bf14cb8246b0a4b50b714cb744f8a14e2996e88a1baec530d89051187bac19f626410616828b412d94a29860b897ec1bcd5229851182a2454120b6b0fb587eb43e560eab075182bac76bd442985cc834645e955829847682c4c1326171306c9822cc1d961f4b161c85e62df93172d0fb687dec3e561efb3be851f261d566b31065f56f265c124470b5e4cf944554256c934d88a892c7930e41051087c02fb9317d30419830cc2e260a9306c9822cc1d960c9305a5834ace39149c9869e8a562e39338890bfe9fb243ff941c9875593b22fd9308ed16bc8b3e44c594ec985238d804f3a156c99ac28264c530a2ea0bd64c362414460d132f0498924130a084506228389c1a4e0b57040785dbc3ede1fef040f8307c143e16ef043b835d412d20e853ad882794da92358505898324c1326171305498364c1d960e2b0fa58e22462d23f210ffe83b3cd0927e48b6a4d6c242f4a1fa52f248254c2ea6171306c98252c179631691f28981241d9e7e49845c8393abc930cd10468986241d9e08b90727992c4a0e24d710b898c5a41d965249b42487ff2c4930ced3c2483874123a0b67065b820fc2dee0d7504b498fc2f0932b830b9f92122d0937689061152126113e4048b824cf944c31208d0b024d0dc4cd114049b8c48339412d21fb704cb831dc1d6e0cf7057b85f1c3f8e2641057587bac1bd61f2b075582eac130e0dfb35988fcb4128e35af0bd08208cb6123aaf068285edae31364090f8795a22c31309891e20829449d62316915509fac2ed13437110f855a26134e6c88b344c308c12a63ac90b89836f445c94a898676837ec170e3f2d1ad78330c43d20822b644da5c419da79d11bf783aac6b5e0b8725989a2c42f425dd10fdb833dc15ee17c72d84838141a0a17051f968208c2f6e45d105db56c2611da6c0905328b8242fa61fd304198b5e42e2608930549822cc1d960acb064982d2c62d232e9131687ff42ffa1f1d04ae8ff7c2ef95e0986c48288c185a0a2d0fd3820dc191e) (ReplayFast.packedGroup 6 0xb1d2ae08d932f02b080104769c124de4267c12af28302c14160e0b06858b1342e26089305498364c2e66094b05998372c13661ffd36f282bb43e3a0d99051087c62dbcb08ed1a7c8b072ebcb1ed722f25579617aa75c506ea51796f1ca1fe3040982994c3ca0e1f24b893b92c3cb0c233d389af243e466a7138b853b96100209890bc497be411de0b35382099194f8ca171305899171480ca0ab304d982a4c1b260d5306858334412820bd4bc72d2d949eca77510f77924848d4a6bc906e78253c11726299261253d961c3e46a535e490d94119e0e2f140f822e4c5314b6587429d994bba20e1f21b2d24842dbd7d6584768308c1a7a0b3d0b91838dc2e2e5d2506fe87d7c1d960bcb2ee885c4c1b2617df058985f4c2ea64978a732d9e648cc97665870f830fc8b425da4a332c7bbcf7497a658f79827cc2e260a9305898252c156635851bb45f1963f26095304598302c19a22ded05c85919662b24065058985c4c11660c0b0bcc8375413d246f8a032c20048b8a1f010559826cc15260d9306a98342c7f897ba5af9292e94e94a1f5ea5d2c7b5cc74a74a5060b58e96a94a65a5059a97696e2423585236893014fb922e08b2d2daf24e94a0a5f06e785b7ced4a08b904a791a9414ca38893538838ac4a423584bb52c92dcad4b372f04b2887928d4b6aa51ac29f724b7916aa585898324c1326394d0b8982a4c1b260ecb071587d2cd09174a5b6e0832faa94b17a50fd2834142e0a40a5385298924197d70a58b9785ebcd0320a5ea052d3014fe4b71211ac257c96ba4a76250f6b834142e0a0e1722d09ac941d562e82b592d3b243dbd4b2586c485cac498a28f10f9587ca471b55d2584768308c1a7a0b3d071b85c5c1bfa0ecb06e582f2c714a171305498364c2ec217d3070585d4c769a0bd4bb12c7b5c1c2e662594a887b84fb922e0924909e9c4d4e271711c445889618ea0e1704ba9d092b84b1f4513a85b096113e4c25928f8397ae84b6799044f87c3cd04944258b78834942ff158258fc898f12d04b6099065f5209614320b99045982acc2e260a9306d9831cc13e61f99289455f1618560e2b0b8982a4c11660c932cbc52f1618460e450b749f712c78b0aad0762820a2fb8b0e651f3c893e2db8b0e2b05499e102eb8b08010668935e411a145c5840085e64173261c506a982a4c1c165780b0e2c200419a263c9046857b1610020c23224283814be8a0b230b9b8225c15ee1f390fd482b842ffe0c850542825bc135e70693c62910a43e020eb313849b1e2f18b0b1306498ac642e260a93073883b4c10665819192057d162e724145063a9b4a41d560dfb06bb82cfc3dae69450bf38205c2dce7545054b83214150a0be72e0c8379aea8b17a104f08305c152e35af25988f222d28b1fa9057087bbccc32616939dc5051611da0c233922834f4167a0e370b8b833dc1bfa6f050fd483b2c60626df8b922c200413120c232fc282e142f0a0e570bf387edc3f520e1f064282a141b5e0d2f0570934a4e0d21f0106b8834645b095f858f6b91614102e16e7067382a5c190a0a8505f38379c7dfe2dd121c294ac4f0b143858bd0827844b5e0c1738908285cab0b4b3106ba952128b0b5a8528c28e2243dee47b1054282edaa30b4e850f7b87b846b0a0e7738909e1229d0b1ef73ee49a5e45c120e7726029dfc2b50b1fa9324282b8482b24c050b8982c4c12960c2b36fc8fc8497717485a598952166fde35aeb242c2b84b4094485a77c831d4b20a1ed73782902142fce0ae10fdb50216d60a0897057082bdade0b08ed0611834f4167a1717067b87ce4b9d23ad0b582c385c3e72550506bb54c1613120c23073287f14104a0e490f91824b46f1d55059d6885b84e242790595c18397ab20b17390f6b944143e7e4a04a882c23b418460d3d059e85c5c19ee0dfd0fd483b2c2e260b130f829b7e2b40b38891be890562940b2e953ffc5c816162609930b898364c18160ecb0fa58c90a980b0c233890980142e260953076592d443ffa0c331a3f826f467a160058be9830ace2b17ff9b7fc8385abff373991e565bfe61aee1fa92efc835d43dde41590b8982c4c2fa6094b06159b7e471123f2134ac8397abbf31eef34fc5b7e61b960bcb05498364c1ba617530b8492be43e1169f9a0ac85c4c162617d306158e224e2b21edeaf7cc23bc8a220aeea77cc7c3c3dde6f78ab7cc37ec170e2f1ea37cc23b4103a5be106ae8802295f3080106688234414822ef0a17cc302c12160d0b0b8983a4c1b260b1339f4593e616621f0907698f144aeb168f98600833b419860ac3068e87e743faa0aa1056a5bde63dae7778a7bcc25d4dcc17779974a98de2aef316db067d887842eda0d89051199b4462220de3153258de63e7e0b3f38bc835dabaf317b7254482eda9af309412f505d5e62fa608330b8982a4c1166597985a591e62d2f309752490525e65c124b50b8bcda9e42f420ae1040b82a5c2e7225af04f08305cd6620eab27649b4a4e2420a16b53cc5ce4e0f14a7984928281413ca39e1052d509e613120e490448894e2d8f3080104c487c242e120c2104909faa417321f49315c82acae0f36079070b541e61d564a88b03cc7ea480f3661930b49cee4d7926a7120ac9f7248b82171338b882c4ce2b24bb9aa6c9f2e2e7730989073a95364f97248e9160c908642e1276b9106899ba4152632e906298354cdd7275e923d4838c41c920b91051485d42dd7308012f6c93e62ed73080104c48350414820c310bcc8b5e41c920ab3051498ae615260d530ba85f2e61002098904768308c8c720ed304e98374c17a61713044982a4c1d260b13052985ccc12960ccb042982ccc11960d5304f983acc5cfe179905cc9ef64b2720a0107208d0243dd21f190ba88257412a209fd049485ef42f460e64ac9cc200411da0c23235487c043fd21719051087c742ea209fd05c885df419c630b8a31cc200411da1f090b84940e416261f13064985c4c11260a930699822cc3e6608330bcc82e64c7b20d4104908c2648f5264e8a81cc2004f8a2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f010f9487f0443020c88a316c27141d062b9106a385d1c3e560eab075d85eecf85b36e1047a9c4c2d85b08ef222a8305ae85b0d852a16c5e1459ce0d2ea216c30041b1267cd301682db410da71cd05a4580b61b1208fb067d832ac1d5617eb0fb591b34f19967cd86008362419820889055882d2410da0b6d0fbd823ec3e560cab0b9587eec168e0b81055087c841b1a7acd13d0837d4572171cda36682fac2fd61feb0f95832ac1d56172b0bb585eecd59a0c88a366c2ac4b0497acd87629cb32b59b1ef106a85ab361be2088d280c5cb36138a27a0a966ce02416d962cd86c48288c11461f2d2768821b416920dc525f4593362de2380906065e3365f9a0c88ac66c30ac1c5657c50b8982a4ca7320acea066c7bac19f60a472d945bd3619da0a23067e826ec10f6080705c387f0c1d3a0e3d050e87d742f1a1f8d0fba87eb41d0609f51bf85d5361b1217c304c382e1c3e560eab05758211c19f60b492d9487db4115a0dbeaf26c88b4719d6e4dae3482eea9c9b4b25070b825d49849664d87638305c71967654ad26c30041b12172b05758c67aa49b505538908a882849b1ed7380687bbc98996c4d87428387a989b1f3f072f82cfcc41a784ca226df664e6a9784d97c896136e09a5f8cb426caa64a0aa24beb826dbe342f9e08b9070b91a94169d5f8da7c69be36d7920e16a7c6d5e34ef1b1ee1070b55e36f4e26d8d06bb99e64197e24b7070b91a94a0aa7dc917048234410a24d8cb6c6d1cd411d94d8d851193c3419ea0c4d0f6f85f3c169e0e3f1e6d8c96c8d1a0a891ece85dac97021743065583a8c168e09c5240c51a3610020d89047682fc43de2385d043782d24115e28bf3c8085baced0208b304d9832ac3ffa17fd0b898364c198e6df50ff98342c15da171d2f86ca9841c4209d4a786c7ffcc21a28bf055983acc15260e9306e58212c2ffa0b4d073e834343dbe0a3f0be782d3c2e5a590d0b928aedc41ca0a88ac86c36241692659905ca8360c46e1610da306828fc2f9e0b4f043785cb4447e09c52506957428c1b0d4f04ef87ebca6324a0d875587dace2222f00b106c2b941a263d7f0f7b9655450754c0d86c487bac3e360d9b0b6d839ec19f60b071d5b82d22e01b1f3f387494fd2c01b17c5050c83994168a0e45142c53fd6144609650f928879447060ea30fc88ae4410fa1ff5391854fd63dde5df4b1fac2494963143f585de94a643ff95df59b7497bd2dbeb0a23073e9250490423ea0b2fac308c143217c50732907d43e463ae505be8f74413f941f59e8085d1450f15ef5872f823b4129a0e4d227a8bbbc95ea2dd120409acd42fa54af5ac148b74411da17d304198b5e42e260a93045982d2c17326175040e513d6167e48750bcc82e6411da6c752c149d9d4c2ea081d04a58352c2e2608930769834cc3de60bf3060583b2c10160acb0ffe9f5d4e2ea09d4bebac2004184617410f8082254cdd2092105de85df41c121fe9067194f42e2eb0801059085d52c2eb0801047687c74193a17e91df49fb42eceb08010476962042ffa2c4d0765932642e26173304a587c64103a0b21064e82752d8eb08010476825741aba171913268b13413aa17410f80521d611660cb3055983acc13661713044982a4c1d260d930be9824cc1ce616f30ff98252c19960c2b071985fcc13e60dcb05e98342c3ffa17fd1f909e6d4a96a7ab4bcdac2004131208ed06119bf542efa171d06718238c13aa0e650baa838841a420e0906948b0c2f56b080104768308c15da0e5d04be92504c04209d50bd182d041cca25610712552d6100208ed06119ccd4e86a0db9057682c641cba0cb924a098084602a09d50bd182e8c16820941076451cd61626264d1c9c9acd62e26095d1ff85ccd61002098904768308c7dfe57c52c40980d411660cb3055983acc13661713044982a4c1d260d930ff98252c19960e330bf9827cc1b960bd306858fc843ffa74350576839749282602104ea85e8c17460b4104a0895846211743584768308cdfaa177d0b8e8338c3ec62fff04ea835c42ea960358bcc82e6416320d191ce95bf5611da08b3055985c4c1526094b06e58c82410396bd585178e48444c173d58704839e41ce2094519205f75619da17830462937566dc20d9d18bf55756124a5b40b2eac5b543e7e0b3f0f778385c3e723911065f95614edaa0ae11e4487b5ca0aa1edebb6ad6b5418ea1ed7222a9fc94c4915ad5b6e0835dad5ab0c01067682aac3ed60bdb0fed830ec1bf656f91f9683a24151235af386a82e0417420c350fce83152e1ab0c010676822042f820c350b6e82b52deab2e7f12d7824bcaeab179932aa82e628eab0e3f0526828fab6ab0ecb05a5834aca49173558ffe8d604157a09bd1b6d5f5561b121f2d0fc182db411f2086d1d58595561002306f04765e55617720cb8acaac2b946c02084705238251c3e560eab05d598442bcab3f2104a85b9564c5a61c50bcc5d95672225ec5060487cfcc44a089f0f879095294ab7ac904275c956fe4a5054a92adeb2418bd625585f8929e284ab7a95059f85ce4eb2a1ed72eca87bbc1c2e4455a82a9e412f0ab080105898294c2fa642790f8054156e242479505328e22418560d2b0b898364c12a60c3325a851e5618464c05170485f4c1866347f0b898364c1d960d2b1caa576563dde7905389099142eb2b16d5070b87b843dae6195390287bbc924271958bd283414f02961958fd2829949dca5e9585328e22418560e2b0b8982a4c19264314bd4ac5ce49cca17a13eb28385cebca0e050bd287e94134a1ed7304a99254980a7894b24ac387ceea208eebc4adc254eea20a5f301893092e12b16df2ee8830fac12b6069390290c542e260d050b8282624184678150fc285e241c460e1f0577834bcba2a44c106f750c5612a60c0b2af25745611da094b208a8354c2ea60a9306c98382c17960bd506ea8f3b43ffa171d2df05045611da0cd12af28282c1c160d0b044982a4c1b26085307458312c11960dcb04d987ff42ffa54150bde8207416b2095d06cc5505611da) (ReplayFast.packedGroup 6 0x1fad2cc183aac3dd61feb052385d1c819a55310751826d4c599598386008362414461f6b0bdd82e1ca3025ffd07518251c17560deb05a482ac41912088d045089cd494b94a83851182db43ef608fb067d87cac19560eab05758306c108e0bbb070382d1c170e518122169b7a4fe060ea30ba194ff2fe070c0106c4833b41d06374d1b7085f0ccb5a309504b282674191a0b490554971843e4209b1252e5740e18020d8906768288cf7fa45dd075582aac2f760b8728c09d00c98060ea30f9683a0c16da36e10fbd823ec133a1f2b06559718415d60c1b05a382ac413623d6d154582d2494ba096513af5300e19fa52bcba01c362414460cfd043697ff41d46084704a387cac17561f3b06f582dd490d15ffd867687cb41d0636e10be1826743e1a080cbdfec288c114617430fd69fcf4a7fb0c0106c4833b410f60b8728c095fa4679a17c305ae87d741bea09f50fc682db43de208a10fbd823ec94ba1f2b06558230415d63c150bf582d2412ca0828ad7ec200411da0c2337be82da42ed217f7074782e3c197e0d13074290e741a1e413d041e836649afa08b3055985d8c2e260a9306158372c4aa96f7dadbe82b941d0a439d06ff85ffc1c3e705cadbed2df4c6fa0e1ea5bedd5f48cfa17ff31bec344c873a0d890511833f4a4f94d7da8de96ef2eafb08ed0611834f4167a0e3706ff8344c873a17df041e837f41d960bcb0b898364c162617d30ba9976742e2d467d9c888362414460cfd21ce9c174a4fb413d28de96ef41146447d07559a1f415620b49399e82baa88fb0d890f75833eca599687d8600835ac3ed609bb0bdd82e1c191208f504509577480ba4a5d172482c941d8279dcaddec3004a2ba4ed10444822841d564a5d06b5826ec2f760ec1292e9577411ea5c6133988330c181a79dd04568cfc2a37b0c0106c48288c19fa50bd0444822842e524a5d076098af49da20eab0bdd971841d4652bdb99e8211ac57b0cfd399e833b41d761efb04238231c11ea45dd075585eec170e26df202e9f6046a9150bdaf9e9c064817b1f6b3f9ec3aac8bb95f3d8600833f413620db1252e832843e427d3d045282aa41836733d8f9587cec3ef60b750bb65f4f614464ed1075585e6c1cb60e8705c383ae4884a613d074185fd41d4625a105b6584f648e62954a09ec30041b120a23067e9a0f418da0ca90f94917741d561f6b0bcd8396c1d0e0b870644826c41b624a5d075c832842ff22535074185fd41d466ddd04235a0f61b120ced0511833f483ba0de30b71917741d560d6b0fb582e1c679a1fc30be1823742f0633e52aee83224156217f505a482bacdbbb1f2b0f9d87dec62c155dd860082284101145dd867e94e82f3bb0ced06b582e1c4dbe33cd0404935043f8541dd86008288c8eba78dd380c8228494ba0ec1292e83a0c1d46084706238291c128e1f2b065583aac17560dbb04b5826ec1bd60809047a94e72f1bb0a2305b585dac3ed61f2b065583aac1d76084705dd8dc7c11ea0ea3073683a0c1419475d86c4833b4156209b106d882d2415d61eeb06f587cac1d560bab05358276c1b76098704dd8251cba6208f5117f826743f29515d86c48288c8cba0b490575837ac3e560bab0fbd8251c6949465d845682ac416da2a55064452976180273290ff05497618020d890511823041d8226df075587bac3fd60a471b8f93b4416920ea307369e3a2e0bb0c3f055b9be74152d405d86768360c69760e0cb7ced49347d92094b05a587d2c2e260a9306c98254c106609932ece54e761b120889326650e76166a172d36ce5767654424978b6cedb27413ba659d041e92c72cb3b0c0106c49c67416221711041e95272e33b173f0600833b4f53a1fe5040a87dbc133e669d041e8347acd3b0d7511c487f52f53b083d314e94a7416be5e090fbf54a76b13a0e5eb14ec35a41b2e090f252a85b9ad93b0ea7049f8269cf139549d8453832541aea37e0bc4ec27bc9e39589d86ba87db43ef60cfb0f9583aac2e561efb061d8a07cefa14f1dbd0e9b874963a6d1d0bab8303c1a3e5255040b52c7619da0a23068185c0c15be463106ba9b932da3b551d06b49e4741c1d551d8f879c474123e791d86ba9774443c20eab34345c476fc3a0e850b6f97744cba97e1d872f835d491316e1d86768288c2e7a1f3d046f835d4c4d17a1d8b6a85cfc2e1e1f1f045f8227c3e1e7655070b87b843e7e75ed0f6b82cfcb03a41ed362690db2b03b0cbf04c48308c1d0a54ed2316916b41d561f6b04dd85eec6c6a0e89047a8e774106209b132d685d8c5e021f0319199093410260ba50532950b4c3c975edb3cc909b483da1797055b953b43f2e17050b7483914693e3a14a0f6c262418460b3f21b6836142f0a1f850bc48293c1c3e54ed069785c142dd26ce90bcc8324419660893046985dcc2e620c78aa76c288c1b6244c10bc1969b41d561feb0bbd833ec148e174705b69adb4aba20ea30662820a42dc60eb50be18c68467056b6d856297cc46e9a7019055a8e37a86db726d0bd287e942e0a0cbf05a7822bcc4b20db10bc187ff4117a5a6d075587fac148e1747373682b1469916e6d8511957441d460cc50bb1820a4cd123008ad36c26ec2f7608f505065c9b6fb922e09353882d3a84db0e59059f87b5c88da0aab0755916b48c5a0cbea236dbeb42e0a0cbf2316916b4b35a0eab0697826ec2f7617833e165beb6197e0c012316916b41d561f6b04dd85eec11ea432d32d682e043e0617830450936b410620c88a6d6c26241846742d2cd6596b6e26236e0a2d6c7fac8d9a55d0acd6c9544b55a0d050b82821bca10208af0be7836c4118a08b913f69f4b4749e0eab0fb583222b55b08010600826241b127a713ee49b6345c1208d106689c5c410a23889382685f3cea5a1f253e96957441d561fab04dd85eec11ea432d0ff087f0419421f0135788d1041cfa0e49049c830a413360b49065585baa865b09b1139a5f4b61d8a46cd04f28e6f42fd5752d84008300413120d89051183a8c73ba0847061487cac1c920b6b0fbd8d10416da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ef1aed8f5b4cae60aeb04f587cac13560b3b0503834ec16ea0cad1264821f4dbd1657385118f36c1d4579738511833f4fe660c1f044b91e0ce86663e90fba825bcdf2657e906829ac64145e73b30fef8fa143e9e08b91dc4833b4138a5bb30756951cc3f860823046190e02a8e70c0106768288c19fa0b750f9d822ec3e560cab064d82d1c55160d1d1b708230c3eba086312ad82b0411821ed8add9c3624169273332a895cece1b125cb30656956cc169255133b199cccc138a4042aad9c300419da7a3306e29010c1172087d0fc896acc1a3a08c30fe187d742f1a08a1044492974c78a0ac121598206ab5670ced05418aa2c10461f4706ce90ace13560a9b0f6c572ce1b120a2307518211c1c8e09470f95826ac17560b3b0fbd834ec1bd60b493d199accafe676c2d349187dd4df2657e904f79d954e8660e170f6b958cad6670aad351982db2e6670c0106768288c19fa0aeb04f587cac13560b3b0f9d8351c1a760b7506568aa2c1a3a36e1046187d7410c6178d12648228411824a5cbb19d98cc19d956338f77930cacc670983056293752f4670cb106629e10ad4670d891be289cec49920e8d04e49c062f8670ced046187d7413194c33bd91950cae8670bf1204c550ce13120d8906118288c10de0a3f068295f14f4e26d8d3ee48a2fc5c127901045982acc136608d10b8982a4c1b261ff304f98372c1a161ffd0bfe9a74c134617a3075183994128e1fc505d5839241bd63538b4e9c200418461f2324a0825f4162a5f0cbf69d5b4c9da66923189553b4e11ae08ef222a55b4e3ebe69232e6951b4e56965cd33269823bcf9a60eab36949be8ca0aa0a5ebe69c2aacd9a55cd391e587d7ad9a764d326125334e819a478324699dd4ac9a7097534919bd4c625640cd2469c2fc41d56179b072d826ec10f60b87204c5bd4eeea6222b38c95dd4e18020ced0511833f4819a24150755839ac3ed6179b062d826ec10f60dfb04038221c170e09b90fba95fa4df2644532a409094c3ef608fb0f95832ac108e17eb05a391e041d460ead1545838f46dc208c30fae9bd344ab608890460820a284a70d890fb685db41d5a0bc906449e10c1d1a273aa229c36241446559305a491e041d460aeb0f9587dec3eda0d633dc95be4e1802086d0f789c0641b1a0cc12d8c5ee4e18020ced051187db42eda0c631b7085f0c1b3a0e8d0bbc9c06419820870aac9c3624108e09470f9582eac3ef60deb1df85c64ef646524d374983aacdf4640cd15155ba4e17b609bb043d82e1cc7d21f750437834148b826d8d3ee48a2fc5c120ab3046883344152608510f888372c3ffa08bd189595fa43dbe0a23391882ab4195a0ea331188e8b2be270d1324b85bc4e10021f0105c8828842ea1671384f487ba47f5d7b1385c885d42b627094b0fa585c4c1b260ed304c990c4e10021fa9125793a043e114d13aa8989902ea271f053d645544e15d61eeb06f587cac1d560bab04c3837ec128e4780b089c7ffc15c235850ba68d86416254e138400823b41642171904ea8327410395a1384768308c1446796305018240c3f1e0c1f042f82dfc13fe1fdf0bff8344c3e0a083d36b1821341c9a094d35ea9be8c18fe0bbf075585cb42f760dfb05c398b8c19ca0d650fb282a143eda40430fbd823ec3e560cab071d8211c118e173b05a397b8c93c60ea30741821f46e9949e3867687eb42e860be30fbe89e0417855ee386768288c13860dc315c883a8c3f5a0be30fbe834d41a3a0b95054e836d2c5c70a232aea9460412de3d050fa7822e4aec626410fb687dec11f616fb0f95832ac17560847046385fac168e1edb3ff493fd457c95763851182bac2dd60deb0f95832ac17561f7b06638251c12da7fe92ffe83a8adac742f920ac82f542e2624b1058990192f2c7080104c48b72490c60ea505d287e9471124fa3259088ae418560a2b0695833442e26089306c987e4c1da60e5306199318c17121f4904a89b18e18423ddea631c2004c0c60988aa31d8964a49260490468935c419a16863bb149033290c71f05041e977d4db456063872482e4414520a411eef5be8eec524ec8a7d1c3a94174a1fa51c4488ae41c560d2b05498364c19260c331d68951c287470d890434829a416916da3b3129c814e32975a384769728c2dda1eed041e82004aa860ecb04e58372c17961713044982a4c1b260b130be985ccc16660ab30ba98a8845c122c1d04689871414421799068287c62b9471f3f26515b28e3eba178ca651c24fcd2460cbf0689820f4ecaa0a3f062687b84f6460e3f2c268341410de508105f882b0c15122ced05b58e82447d17b238ff18204c3f4a0a6530f25cc8e3dae5d230be7820f43e7e2950ae91c23b4184609ed069e82cf477920c2ea291cf36c64b62f7f23c05a48e19ea0ea704f785cfca88659553ce1820f4ec461ee1054b5d88e11da0e85351182fb41c6e3f8d2aa15a88ee4461ee105735c88eecaa1f3f0f6b8262419da0c230fff833f4508a0ce105898324c2e260a930fa982dcc2f1617cb071582d341a1a5a4321268204c174a38890bc285e242e6265c30697836c4799a178307448e37c11d66e4304ce826ac2eba0c07071e5970e5abe088316735e70e2e1e0cbf07428e0fcaea2083d3b2a87cfc3ffe454306868f36cbc9a0b4d05b585dac3ed6178b0fc58212c3e560cab075585c4c15260e93057582d1c1626094b06158354c1b960eb32aa19fd0c3fc608130fd28ae0496857f438bfe87ff41cfa08bd2a9882db45bbe447d0f9685d0c6d9e3c14a5a1d09342f320b9912fd91e6414ca61c506f382f9c15863cccaaa1c23b493920c22a2a1d0e74817a0cfd054483a24156209b11a65969328287388930f295f1417cd6e4385b5833ac3e560bab0f7d8211c3f0e5b80ad21c5c141a0a26cf35a883aac10de08af06d88f3341d121f433c6e93b42a88717a12d7e91e0c197d7843860087dac191208a105f89297415822600a021c23b418460c0337c1c23b41846090304d79c3043e9d478385118344c1d0a5d030b9692a0c10da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe753aeddd46c62d2094b05a59a76c3e9559dbbf6d832fad3b7171305498364c12a6083304c99f8a2fdb70d8928ad85c3ccab61f1f366d9536c1a1a3cdb2cf5948a46e5e1ef104b282d247d060aeb07468f072d9b70c752b529f4a47d9d54dba1ad8305c3e4e08d70f9c9036c14be5f5b3a8d9256c707d40db859a9e414ad495f5ba6068297c1d56751b0fb583a1c170e495b074482a246e5e0965049285c94b735435b8b9c83a9c8336083d33269d95456964ca2b2adc3624129224b71afd831d492b70ea71b4c9e3aaa2b70d8927a88d2fca0b64e5b04a48951a9cb70d89202d89e7c98b60e8905449516c15e20b490f75837ac1d560bab06fd95be4128e7d80a62dc2dac9a366e42aa2dc300413620b810b95912443e560b6b15c782a22a0b7325b1ad79148a80b74c0d075582aac3ed60dfb356a83a24151235af2a898f5b2b7370d89051182d24449e0aeb06f587cac17560cdb04a3827943e4a0ea3309e82a0c60fd799b8bbd9e26c3e4a26b7156f5c66e1b1209c90fd85866e3e726f9ca0cdc2734d2457e9b8604883346b525a9aa74dc3434b3d5769b8bcd8396c1376087b05c39d0cab537080104c483b4413a24f790fb358a6e75a24312a14ddaa945442546304a582d2c2e260a9304a9820cca8e1789b8f7585b6c148e43a33e0c5c26e2f7a0b1d1cd45826e98c60b890fa49b18cf0a96f1bb2fa95c6a9e372aa116e895c6e18467d993a0d87ff42ffa358106be9f46c7b0217a337ea8b3c2fa370c230f919b7146db54d1b94e68d6baea370e75392a5546ecbd61f00b28dc251415f20e64bc8dc200413120931051887c041c920d1919bc87ee413315e1bb00692092dc3709ef1c889186c19ca47c93b145186e197e0d8905119d214185a1f6d0fbd833ec3e560eab0b9587bec18765268ba0dc7bcca93209f2b20dc293491d24669327c9f2e2d0370a4d18d75206e592a31aeb80dc25a4c062281eb00dc30041b120ced051187db4639a1f7b2c7487cac11820aeb042382e0411420aa10fea82a7460e2086d0fd682d241d4609c904318ce0acbd7098905c483144f62559eb8f6b927aad3d76923074b527ae99960eab063587bac3fd60a1b065d833ec148e1747056399cac130e0d870fc387cac19560bab0b9585f6c1d761fbb0f7d8246c10b60bbb067596dac107a0e5ebc75c5ce4107a091f0faf8305c62d2094b05a587d2c2e260a9306c98254c1066099317048d614b5955b6b8753827bce6d54b6bb5658305ae6d7173904eb8397c3dde1f1f3b2a82cfc11da0c232fd58300c94d60af704f0825343e0a0bbf22ee8288ce356172d2a9082db480861fad2a989dba41d4609630fde82064faa94a6b86c4833b414460c09349187dd4112e1ee13b9582d24631666ab385583a8c15060983068e826bcb35617051eb696094df055fababd585e8413c229ed06bb55eae83567bab18c551eaed6020d76bdd5c362419da0a2338d587dd4959670ab075182a0c195a0d1d05b6821b4169259ab05f8930cc1c2d59ab86009c0645dc63864b8d5c288c2e5a0e831a32506ae631666ab2565835dcaa421f0539368385acd570c0106c4833b414460c09349187dd4e1560ea3065682db410da0b4919328c2543f7a09b5068e820a411623d6d177182e02e15717430fd69cb2c131a0b8d05b68bc8411aa5accbb95dbe4c3de20a88b395c3a9c13ae1eef072f827bc107a1739059f87cfc3e3e612b3b2a574ae18560a2b071585c4c11260a93045987ccc1696179905cc89da49c261f18b095c288c19fa63cb06bb9a48ca4561743056183a8c1c2e1ee12619821b416da0cad05ba548ae19da0a230fe185f0c1d3a6bcb046e9df2c1d460c6305318260c16da086d04578385c2e0a1ee116a89ec8ce09a4c33312a85f3aef970d890fd68f64416da08a514c582d22d7970ced067e83474662a0e3cb1e5c33b414460c0904f087c1495964d0b31e885eac3e561fbb0f7d91e049d9617c307418360c1d460d1d0fd68da74f8654ecb86768230c2e860d1d27688e284aa615acba5a89e412d5975505276952b2ed9960d76b965c30042e861fad04c682e3417420cd4b665dac04eca94ccb855587eac3ed6179b072d82f6c137617bb043d837ec110e0b870b9c833b4eb1609dd28c087f0c104608c30ba182b0c3e060d1d054187e74170677013ea550d2e16625700bea5db52c107a0cdeb6a5cea6418020d89232582f442fa20dc706ab8335c17ae0a57042b9c0647d92090504cb87d2c129a0b3106c99bc04e8d1464b8fba820f419de1f2704778257c2f5e172f048290e2c62d20bdd3d388252c16961f4b0b8982a4c1b260ed305b9820cc1326678b073b9148cdf260c172e598b82496a20a5eb3c5c262416622dd10704839c41ae20e4915898251412f1438b8bd09148c1cee31691e40896baeb170ea738c59de3419de091f066b9d954c2260c16b8c5c30041b120ced264582f442fa21fd106ab87d5c1a6e08b7066b9c064132e1f052e4582f5ca302405d068e8230cd9455c8b84a69a2a492414c8bb37998f44da161f1f04768308c13de76553e858300c1406090305918337c15ee08970f829c034129a1fa905df9af54a30263f504b79a82c7a0a09af3eea87d3afa172e950f779342ada171fef3bf95342e13de6c2d36c69d954849a1fe304098299471127b2320a1830ac1c560ce7056185c4c1526094d0be1822cc169609170bc1928a2d4170ea505329602cf01608b3065983acc2e260893074985f4c19e6177305e993fcaf017561904005602e16261f13064985c4c11260a93076982dcc15e6083327f9c9864e7a977f38476837b43ebe0cf72aa19d9543e0a094d07658372c137e171305499460416260ab30bcc82e64d3e60e6f2f799fd042e9d69f38600902643fe263f505c0830bc2f0220d0af79c20041cde7dd5068c8bc541d5d66f384768308c181268f306f685c8c3fde16ed2aa19d0cc1d9609cb06e582f2c1cde1713044982a4c1b260d0510a75a3ce3e3e0c013cb982a241d1238cf06f887dd4170257e90be08270419fa) (ReplayFast.packedGroup 6 0x3f2cb90bc38fcc38e0a3eb10bc22bc150a78fabe0bd9bc4da520eab05c39605c115e0a8525449e05efe4e086eac0bc7bf471120c2b071585c4c152608b30649930eabfcf371f075582aac1cd60c3b0bdd837ec7d3e63e729f382a142f0656f8a9f3d3a9c3e5d63e786dc93a9c3dbd7de7b2f39b86c970e0c852b7c9f11c7e5965e786ef9871c13bd79e7b8f387b7ab3cf0ac31f9683aacd0c571e7b70d9be8c1d560aab073587f6c187617bb06fd82e1c6b5e7567275398b9cdd4e4b671f9682b0c10dd62e7867c828fc166260e70b8982c4c129631692bac9bd547bbe0ab30738835c415260d533c2a5839e13120ed3045987bcc7bbe7b990738835c417ba2b1316bc82664ca360e48a5b3dba9cadf23f2d23e39a3e4617e7d87342c94ac462d175678672899048b4e56f91f96837ac3e060bab04a38eabcfb0270670b8983b4c11660b7332339699cfb0e60c73a54831bab4cf7b990bb88c5a47bbe0d4b05a587d2c11260a9306c982bcc106609933c8d5919e14de0abf3dcc82f7462d221d133c55c19e162617d306d98252c10b231692bac8adec934e60c7065982acc11260a930429821cc1aa64bc536d38f77c54320e713c2a5b69e100209890518824c4aa360e48a2d3c33949a2579a7874293d42b34f790534d3c2cfc9bb549a78f79827cc2e260a9305898252c15662b7ab753c321410dd4ea7860085cb4192a1f6d300d963a494762ff0b553c32fc3e7e68a6b953d5be4755e3f2cb153c288c503e285f0b9582aac795a1f2b075587d0c130e0a4712a183a8ad14f170f0f8f85ce4a14f1eef044f87c3c8c4d7f27850c88a648e4e0da516e882ea4d7f63efea393d0c9c173257c535ed932641166171306d9997d2864f09dd18b487f0c1296174b052185c4c1d2608b30f79835ccd24f0a190be287be41332795507325049e85362e090be9820cc1866171305498364cb6a94627a73d9581c18ea5779075582aac3fb60c3b06fd82e1caf8e0ec7060b8947c19ce0e5f1ff795be47e5a35af21fd87d9c2e2e0d170bd087c14ef8e09170526979eaef8f4dfb1e4455f1e1cea2d6923e3c947c4bb23fef2b7c8fcb46b5e17a10f819ff6c9a0e0d770fd487c14167e7c4729a387b5c791268f926fd9fb1c3f9e082f30e3d906cc0763168bf63c308c144673470b7e8c5a412960b4b0fa585c4c15260d93076987bcc1656083307158264cc18e50c707328291413ca21e50f7185c942e920aad101d9f80448d950c7855297d1ac18f0a6f06379f61cc5355f4784c48308ceab21fc5041282afc1c921f230bb887e8c19923ddeb9a3d1d54eca9534784008262411da0ea505d287bf4711222b90615828ac1c561713044982a4c3f260ed304598394c19260b4b05cc85e64c48e7bd91eef835043e020a210b8c85d44103a1f4904f49bc4ac48f0801202382622f88f080104c482764bf0e1efd1c44830ac1c561713054983b4c11660c9305a58dda4808f0ed104e88f77abf0f3c89040082624d1f24dfb25c3837442fae0c570be290ba2970f6d873b2a96334e8365e1b3ec3c31bc149a0a6eb6c3c200418020989061182bf462d2094b06a582d2c3e961713044982a4c1b260b9304a9828cc3de617930539820cc17660e2b04c99021c16a20a51072887c041c921781061882e0415421fd5050a87d041d321ee90fcc88e94674a17c50f919709418dd40878400830042ea24b0705c087f043e02089106489aa043f320aa50fec52c1e10021781074a87c043faa0e19150c829542e414d0784008262412220d11065385f1c174e68f926fd87ea43e0a0c2706d385d442ee20a4d06a98d1442e115607872f83a9c3dae4406bd03c7ea4b40f1f0505709e9c47bbe08d107698374c2e260a9305298252c18560dcb18b497952880f4007340394fec1c2d6807ba898285cab0a1f052ee88339a800f63fb25fd82cfc44d27a7133fd936c41c2d67fb85328369417526e7b35fddaa0462d14bfb870b9e124a7f70b3f3aed58fee167e59faa1fdd5de471f20eab06fd913ea9bf70ced06c185cb4192a0d1d0b6e99a72b3f771fb28fd87ea41c2d71fbb27d947ee83f675db3c24507ee1b120ce704f390f6c9ea25dd1140f85f542e560aab06d597fe4795a1f2b075582eac3ef60987052382fec10467d8120bd93032c9f748fb070b513ee170e78fbab7c9ff6c7e5968fb852690c4a91f709893aed82b84f4e20cd104689a9c4e2e238893ebd8c5a412960b4b0b8982a4c3f260ed304199318c68821f4926185f5ee100209893ee49b634dcaa08b3065983acc2e26089307498214c17a6609aa8bdc33b494b20a22a0bdc2524650e799aaf3dc9064eca96e7bb6c693c6a9cf716d517c8992ecd3760ea7040082624e8f60ed104e88375c3ece4c7b074b9aeec5696743aa63dc2534fd35747bbfdd85e84107a7655243d827843dc20ce6a43dc3024d77638cb184d8b72499457fbbacdd83024d776083d3bdddd9546136664d04ec9fb4cc9a675a2b5ddc36249d36703b22918f36ca45209dd05f887bc4496e0b491b97825947a8a09d92ced566ee8f56743ab4ddc23b414ce0e370b76922ec107a76552aa19734c1d9609cb06e582f2c9d361713044982a4c1b265779058985f4c16660ab30ba983aaced360e6f06828c36ac9770cf5241d9acec14ce0e37245dc33dc107a76550726821fc13c24e9b120a95de41d56179b072d826ec10f60b8736855acee1d4e0d7704f087b5c107a76553f1d93a6caef20eab0bcd8396c1376087b05c394604a4761f052efa87f8c10260a6520a15f8ee9c767654af1ddc8ec2f316e3bbf4d87d9a9c770e4d071f5d8ee889a38890615838ac2e260a93045990e6294770cc138cd5c8eed8ea5d2aa91dc33b4158623df204c85fc4a876754ca61dc2d2cd131743b841e9d952a87708dd074185e0c67ca33f1059292c0290770c0920cd5c0ee1a1a59eb2669580ee3e0a0a4d2d895ff6e19da478104618211c1a3a1f2b0fce87dec3faa0a8d0bb65af6e3de609f30b8982a4c16267798a1edc2cfc117e1f0f044f9676a9bb7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c2f0b6a832fc1a2608bf26679d4bc13de7876ba97c27bc1c2e097516e49049cc25e089f289787ea491f5512f992a978bac25f0e05044f87c14bc5f762f06bb825a4f86d762f8f7093024a14e684d37d183aaca45e0db7045c826daa45f7cd326519cc8a845f084d26175f0be16be5c2fa8c7832fad85f08bf2767530be979e16d52de78275c100209890fff91f3c1da209d104ab87f5c186e09370f9b87d9c971e7e9b3b2a825a41d2d47cf90d8822fc999d5bcf840082404c19d4bcf875387b5c3e1e76cf04eb8227c2e7e0cbf051187ffcb39e0ca30b7f9e73e179a568eace7d273c959e61cea4e7c7ffc1cfe518f0fbf5873e197e1fff2b479863c179a08f6a767c227cceed76cf8fff85d7c1a3e08df05af8335c15be68cea567dbe3c436208e7064b82a5c102e4ccf0b6a9463a999f60cf068f8237c16be090f0f9385ce4d19f47773ba797e3c18ea4b6ab067c385c3e720975075387b84c32a6da2bba7c200413120c2304269613c144e0e570bf785e2410920923047785f9c1c3e1f3904ba823341d9a1fcd2f7c82fbc1bde1fb7059a8c894424a1fa90b708972418160a0b07058242c2e260893054983a4c16260d8b0725820ac1d160c4b04658354c17a668fb0fd282c146d521f01069889634909d584f8b9c95e3c1cbd484f8400823b43ffa0cd104a08f534e1355f8f9a44969dadf1f1fa9057087c1480f1578fadc78299c2e2e09752e9256e3e971e0ea73ec752e3e10020989076882744dc7652e8bec7d69dc3f9a758f38c78385aeb1f0ce704ba823343f9a24550bbb8f49471124476b8c7c7ea4e46d518f85e699ddac31f16d5041695a3afd1f1fff067f85bfc1cfe668f0baf55a3e117e668fb38787bbc11da0c230fff9623c2fda1fed06918259c1ace1737045b8307c15fe17390bff8344cf34e74f6ac47c2cfc2e7209a70753886c413ae4f0f0b8787c7c3dae6b76a787c255c3fee176f33bb59c3e3ffe0c753a8782b441b8e0b9706ab87d5c146e0d37045b835d411ce5cd70b6b5d43ed41e17390f779a43c436209c725fb5a43e2ffe170f2b0783a9c3e3e1fff2707838dcb34e08fea707c2adcceee21b0ab07c7ffc14220bc70b939669c18cd6a0f8fff9503c14220bc704138249c2e4e0c6707338359c1aea42d6aa07c27bc43620d1306ba91fdc1c0a0e850b9c9003c2fce4bf6a007c20043dde170f2beb824041a020a6704b3993da8fef5df7069c87bbc1d4e55d6a5fbc2b9c3fce0ec70fb38225c2e2e6776aefbc5ce43dde6aa70754825a44c821eeb06f583aac17560dfb1f9695be4128e69970f8194e5cb42e3233387b85c3c167e080104c49b3dc1da209d1062485cdc1c021f890fb39681c1d2d6cf7b27b8259ce9ef0af731bb8225ac9ef080104c499ddc12220d1127eb83b1ae1ef08010476837942fca1fe7063b9c744193e0b2f057090d2aceef093f23bbc27bcd6ee59a7070b5adde86ee0c09072f8385cc6ef1fa92f6b50ddeacee0ea90f728339412d2603713209e9dc1cee0deb075582eac1bf652d704a3825dcdc360cbf2d0b94e5c2f4232333bcb559de1cbe0cbf2f89835daf4ef1ee53b14569de2dbe74771c44838ac15260c9305a58fb24152e0975151097a52e8ef0a9704ba89b4488ef1ee136d15e1de2fc60ea505d287e9414ca3889115c830ac1c5617130549822cc1816178b064982d2c197e173f045f8c5a4b16e41b712d79a2645cfe57550bcc82e648e8244b730db8aa64182e081705f38379cb5ae24652544586dee72e7b22a0dbce744c2d25a3712fd91e642f320b99344c83934129a0c7504ba91d04896e2a99345382d94ec52081705f38345c122e0eab056198e5a896f08013389823b2b16f080104769acdcf66e28452d1b897ec8f32179905cc8dda412ea4741345399c4c55317b37b01b825d4b46d6b37870b91ec46b0a4ddb2be29b954f20a47412c9b825a4ec5217b7073b829dca0f20bb6ac9bc7ffcecaa6d290ba687d341d560d0d067a82aaccc6e4637073b91b4ce1496637b61292d628c6f7b97366b93932b46f284505cc91e64bc7572378b6a825d4c33616e12d095f0dee06e0d7707428269cecaa483b274d8c26cb9a609d92e5185e84ef75703785e3900dceca9603784b48339a806f0e9734f583a149d362b4aa7ebc5f1c47f222ccabebc7cfc167e1f1f29eb825dc15ae1fa905709c45aa7af080104c49376c1da209d1070087e24f40e0e96aaebc7b5c2e1e0e1704768308cd5ae0c090fd493b5c2fda0d23045b97b5e3e0a0ae12ccb53b5e3e3e0b3f26ed85b5c3e0a0ae13f4b56b5e4c8268a6b56bd89243e7e1f1f34d354b5e19ee0c7726ed50b5e154e09c72e6bc7ce49bb56cd7b5ab83aa41c2e4ddb2d848b82418ea08333cd39b4a471f20a9304bb83aac19260b4b1bf787f6c7e5a56f918b48d6bcd1f275790bdb5ad5eef2e6f972fcb831d42faa0a1706738a07cdb2e09690b9582aac1b563cad05f39189c3e560eab05d58290c130e0a4705fd8208ca2f61f0306f39a95c3fc608131c449320482856a57a12b8c5a4db1a763b21fa8aa6284af094b06a582d2c2e961713044982a4c1d2608b30f7982cac15e608330715835ccd24e530507228aa62bf2f79a706735be5e1aea701b06735de5e9bb66c09063a9e69c1aed7b979c4487bf48f6257c52ebc5ce5e9bb65346a9cbc37ece54d6397867682e1c679a6d410fe15b65e503e62a7055585d9411ca16e507559e26ab32f1f3f3f4b5a65e19ca26412b7c8fcb41bd629f13ec05fa5e9bb67117063a8e444197e7097067289904ec520deb075582eac1bf60b872b7c8fcb4128e7d811d5792e04a2f668972c0b9fc9c14de61c706375a25ea68e7b17230b5c25ebfce6d29075582aac3fb60c3b06fd82e1c6b5e6b1729a39845cf62f0db923d89e79ad62f09d92c0b9f79cc42e0a3f23d882cc4922e6ea7307385c4c16260db304a58c5a499327a65378d5245eb3ce7816b88bde9c49b6248fab08bdf05c91f66d2929a383aac18760dfb05c39885ce42d461785579871c195d5a17854295be4a2f6) (ReplayFast.packedGroup 3 0xb170f9c93cbc107a7e8eb237c269c117e586ebc37c7e7cb0df17393ad75a1be167e486f8b9c9cabae0df17390f878275c2e7e63af059f830049e5e47af0740820f49b5d47af8fff9aebc173e4baeb5d7c22fceb5d4baf841e87ffcad1e175eb1d7c7ffc3f4e0837073f85dfceb5d4dafab478229aeb5f61af0bd387f5c111e0e9f04cf825fc16fe4f2f041e9f0bac35f170f0f9f82004b55e0d0105938299c9e5e083d0f939e73c2ecd5aaf859f94abc3e3e72af841e93cbaa55f5caf0bab8235cf39e0ab6ae57c227cde5e5f2f048f91ddc109a7f2f13688c5a4119a0ecd0f8282d2c1abe481b04af5fcbe691216deaf97c7c7cb85d6f2f8f8f93cbe134e09d70b8785cfc4362093f0f6b908bc1d4e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60ef8fff905bc9ede08032c3782bfa9edf1fff2cb7823fc10ce0d9f0b9c921bc9e5e175f18b487bfc16960ccd06e6820b415261fbf075f823dc10661f0516e89a06ab2df786f343785ce4eb5e0adf30b7c2f34197d416f8fff824f42f3e09ff067f921bc11be0bcd05ff519be2e7e1f0f393787d5c116e706eb937c7ffcc8de08ff057f8367c173e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x98f0bc7961baaddf09890fff90bbc15a20a4905e38365c186e09370f9b961ba85df1eef233787c3c134e1fff307787d5c146e0d37045b985bc19ae083d279787ce411cd) (ReplayFast.packedGroup 0 0xfff95bbc1ad2082705cb85fdc151e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 113, 120, 144, 168, 193, 206] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h78, h90, h113, h120, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b56 b60 b72 b84 b96 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
