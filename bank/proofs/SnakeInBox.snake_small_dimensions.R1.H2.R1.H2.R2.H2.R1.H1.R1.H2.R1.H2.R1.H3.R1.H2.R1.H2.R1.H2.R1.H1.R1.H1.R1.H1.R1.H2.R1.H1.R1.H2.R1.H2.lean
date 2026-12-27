import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(47,true,true),(37,false,false),(3,false,false),(35,false,true),(35,true,false),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(37,false,false),(3,false,false),(35,false,true),(35,true,false),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
  (∀ z ∈ ([(45,true,true),(47,true,true),(37,false,false),(3,false,false),(35,false,true),(35,true,false),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(45,true,false),(47,true,true),(37,false,false),(3,false,false),(35,false,true),(35,true,false),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (45 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 22541666164743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 79791760605864921497911300)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 88521223397525)) (.fork (leaf 86322065875085) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894341157) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 34637770743847))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105872015) (leaf 131403384938639))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 1482805) (leaf 33538661834789))) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 137221566992417901034094726) (leaf 128107668971721))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 61028331806791) (.fork (leaf 44535523106831) (leaf 61028331806735)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 132505178546321)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348761))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 67626206978075) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 53332555767885) (leaf 68725987057749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 70925010329693) (.fork (leaf 53332555800609) (leaf 53332555735073))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471083827036192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500754985)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 141303419363565) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342047) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4211019)))) (.fork (.fork (leaf 4243787) (.fork (leaf 4309323) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4342099)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407763) (.fork (leaf 4440533) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4407807) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11275427880) (leaf 12080021515)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 1531915)) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362435670) (.fork (leaf 1794187) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 1597459)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14362501206) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 13087473688)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))) (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 1597499) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362828886) (.fork (leaf 876603) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107724912)))))) (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14362173526) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 1925339) (.fork (leaf 16107921520) (leaf 1990747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))))) (.fork (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))) (.fork (leaf 469803011) (.fork (leaf 4496351235) (leaf 2348900355)))) (.fork (.fork (leaf 2348965891) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545744547843)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90719709601923)))) (.fork (.fork (leaf 1105927) (.fork (leaf 39034206347267) (leaf 91819355463811))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 79791760533807327459983364) (leaf 79791760605869320014209030))))) (.fork (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 120900256527653245146988680) (leaf 1204243))) (.fork (leaf 28039358603267) (.fork (leaf 98416693764227) (leaf 46731190509573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 30238650327047)) (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 48929945329673) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 2080612379) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 10537361555) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 52231030431771)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 54429248413699) (leaf 1351717)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044227608610) (leaf 88255274414891845003001860))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 127550160255335989672951942) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 57727649128457) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898341) (leaf 59927477723149))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047372) (leaf 1433647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 91277957880799342247591950)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 132504104607917) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 134702859460787) (leaf 134702859460757))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424767508519) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 35737953558581) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 1564735) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 12953575601) (leaf 12953559217))) (.fork (leaf 12953526449) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 47834057990151)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59928551710733)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 61028197556295))) (.fork (leaf 43435743043599) (.fork (leaf 61028197556239) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 140848787191137255437123730) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327403610181)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 47834326425623)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 135804116066455) (.fork (leaf 66526963769431) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003676356763)))) (.fork (.fork (leaf 143871470702081848601379020) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538582686))) (.fork (leaf 1843297) (.fork (leaf 53332690018337) (leaf 70925010329681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 6913024067) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 16309346531) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 134705544192165))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136904835899561) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004481728683) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 132507192107185) (leaf 149915694034844014924660912))) (.fork (leaf 68727329300565) (.fork (leaf 112434676557187077582389300) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 136905775308983) (leaf 140204310192311)))) (.fork (.fork (leaf 66528306077753) (.fork (leaf 152333840858011647692439736) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 16980599003) (leaf 17114816755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315755)) (.fork (leaf 16846119099) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4342045)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4276535) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4260167)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4325715))) (.fork (leaf 4276565) (.fork (leaf 4342113) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 4473223) (.fork (leaf 4440461) (leaf 4489615))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4473253) (leaf 4555173)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4440493) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4473271) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4538821) (leaf 4456903))) (.fork (leaf 4407755) (.fork (leaf 4473299) (leaf 4424153)))) (.fork (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4522457))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 11274616843) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1138747) (leaf 548875))))) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1138803) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1204283)))) (.fork (.fork (leaf 548883) (.fork (leaf 1204291) (leaf 14362001427))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 16107044883))) (.fork (leaf 10201096216) (.fork (leaf 10201292824) (leaf 12214255651)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1925155) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 117659019165736)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (leaf 12080144436) (.fork (leaf 12080341044) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 548923) (leaf 1531971)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 1925179) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 16107044931))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 15772336214)))) (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 16107044955) (.fork (leaf 942171) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16107044971) (leaf 37716295688)) (.fork (leaf 37984780302) (.fork (leaf 38387613732) (leaf 38521847846)))) (.fork (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39058980934))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))))) (.fork (.fork (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 39864483934))) (.fork (leaf 39998783592) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128759))) (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5374599) (leaf 44162933309)) (.fork (leaf 5456529) (.fork (leaf 44834103871) (leaf 5472915)))) (.fork (.fork (leaf 5538459) (.fork (leaf 45505274433) (leaf 5554845))) (.fork (leaf 5620389) (.fork (leaf 46176444995) (leaf 5636775))))) (.fork (.fork (.fork (leaf 5702319) (.fork (leaf 5718705) (leaf 5784249))) (.fork (leaf 5800635) (.fork (leaf 47653020231) (leaf 5866179)))) (.fork (.fork (leaf 5882565) (.fork (leaf 48324190793) (leaf 48458424905))) (.fork (leaf 48861127243) (.fork (leaf 48995361355) (leaf 49129595467)))))) (.fork (.fork (.fork (.fork (leaf 5997267) (leaf 6046425)) (.fork (leaf 6062811) (.fork (leaf 49935000141) (leaf 6128355)))) (.fork (.fork (leaf 6144741) (.fork (leaf 6177513) (leaf 6103631))) (.fork (leaf 51008873041) (.fork (leaf 51143107153) (leaf 6259443))))) (.fork (.fork (.fork (leaf 51814277715) (.fork (leaf 51948511827) (leaf 6267475))) (.fork (leaf 52619682389) (.fork (leaf 6423303) (leaf 6349397)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6669093))) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 4 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩, ⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scIncC 7 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scIncC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 1 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩, ⟨(sz.scIncC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3268126a01341e35838d018d43468146b808d070d41868086b041a001a87f503f5781f506f5417a807ab0eea06ea81750675704ea00ea87b503b5606d41ad5056a016af87350335409a811ab006a0faa83d501d570daa05aa80d5075560d5405550caa04aaf00aa0f2a8395019561a540a55012a0e2ae0c540455042a002ac3f281f2a07941b95f82e500e543b281b2b02ca0cca8265006570f4a074a81a506a560a9402950e4a064af024a044a802507c560f1407150d8a058ae03141d15068a028ac3228122a01141e15f070a030a86850285602141c15060a020ae081400150ff207f2c0fc837ca0be403e5e1de40de502f20cf2c13c803ca1ee40ee5c0dc835ca0ae402e587390339409c811cbf803907d941ec80ecb0db205b280d90759706b202b286590259601641e6507320332f0d3205328099071960c64046504320032e1fa40fa503d20dd2c1748074a1da40da5f02d20cd28269006961ea40ea503520d52e0aa402a50e520652c0948114a00a41f25e0f2407250d920592c06483a4a0d240525c3248124a01241e258389018943448144bf01120e12830901096082400250fe207e2e07c41bc505e201e2c3b881b8a05c419c5e09c401c50f620762c0d88358a0ac402c5c3988198a04c408c5803107d141e880e8be1b440b4501a20ea2c1a880a8a19440945c02883c8a0e4406458691029140488388bc1888088a0844004587e103e140f08370b82e100e143b081b0b02c20cc2826100617f87a103a140d08350b0542014287210321702420442802107c160f0407050d820582f01820e82834101416090401050f020702e06041a0505020102c3808180a04040805f00020ffc83fe01fe61bf80bf901fc0efce0df805f90cfc04fcc03f03df20ef806f9e1af80af9017c0e7cc19f009f208f800f9c3ef01ef207781b7982de00de43af01af3f02bc0cbc825e005e61e780e79033c0d3ce0a7802790e3c063cc08f010f200781fb9e0fb807b90ddc05dcc07703b720db805b9c3370137201b81eb983ae01ae435701573e02b81cb9065c025cc117001721f380f39c0e7036720b380339874e034e40a703273c127002721e380e39818e068e414700473870e030e408701073001c0fec83f601f67f0dec05ec80f6077660dd805d90cec04ece01d81ed9076c036cc35b015b202d81cd9e0cd804d9046c006cc3eb01eb207581b59c16b006b21d580d5981560656412b002b3e1e580e59032c0d2cc14b004b21c580c59c08b010b200581f9983e601e6437301733c07303b320d98059986660266403303d3383a601a6435301533014c0e4c832601267e089800990f8c078cc0e3036320b180319c3a301a32051819198246004643c301c33c0c3034320a18021987060306408301033800607fa41fd00fd30df405f480fa077a7c1bd00bd219e809e9807a07ba41dd00dd386ba02ba405d039d306740274823a003a787da03da40ed036d305b401b4875a035a702b40cb4825a005a61e680e6903340d34ff829a009a438d018d302340434801a07ea707d403d486ea02ea603a81da906d402d4f0cd404d4806a07aa60ea806a90d540554e02a81ca906540254c115001521f280f29f03940d9482ca00ca61d280d2902940c94e092801290f140714c0c5034520a280229e1c280c2902140414c00503f920fc807c9c3790179203c81dc983720172433901393f00e40f6483b201b261ac80ac901640e64e0cc804c904640064c3e901e9207481b49e0b4803490ea406a4c0a90329209480149c3c901c9206481a4982920092438901893e0448084900240fc4c1f100f121b880b89c07103b120d88058986620262403103d13c1d100d121a880a8980a207224191009138222002243e101e1303840d8482c200c27f0e84068481420242601081e0907040304e1a080a0901040e04c1810081208080009e1ff00ff103f80df8c17e007e21df00df1c0be033e209f001f187bc03bc40de035e3e0af002f10e780678c09e011e200f01f71c1ee00ee21b700b7180dc075c41ae00ae3c32e012e201701e71839c019c434e014e3809c071c418e008e30438003887ec03ec7e07b01bb105d801d8c3b601b6205b019b1c136003621eb00eb181ac06ac415600563c3960196204b008b1802c07cc41e600e6386cc02cc406603a6306980298864c024c7c02603c620e300631868c028c404603863830c010c4106000630fe807e881f406f4782f400f443ba01ba302e80ce88274007470f68076881b406b460ad002d10e680668ff02680468803407d460f5007510da805a8e03501d5106a802a8c32a012a201501e51e0e5006510d280528c04a038a20c500451c10a000a21f900f9181e406e4417200723e1d900d9102c80cc8c132003221e900e91c0d2035220a90029187240324409201123c01203e220f10071186c402c4406203a238344014443220122300880f08838401847e1a100a1101080e08c1820082208100011c3fc01fc207e01be182f800f843bc01bc3c0bc033c209e001e187b803b840dc035c382b800b8439c019c302700470803807d87c1ec00ec21b600b6180d8075841ac00ac386580258402c03cc30730033086980298780980718418c008c30430003087e803e8703d00dd082e800e861da00da102d00cd0fe09a001a10f500750c0d4035420aa002a1c3940194204a008a1802807c841e400e43c3640164203201d21834801484324012438048078841c400c430d100510808807087c184008420820002187f003f040f80378382f000f043b801b8302e00ce082700070787b003b040d8035830560016087300330702600460803007d060f4007410da005a0fc06803a820d40054186500250402803c838390019043480148301200e208310011078210001043f001f0303c00dc082e000e070ec006c0816006606098001810f400740f81a006a04150005030e40064081200220700400f8083c001c061b000b0101800e80f068002808240004061e000e0103000d00e0a0002010e000600c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c506bb4645608020dad05148226416ed1a1584038336c174d1c1585ed8219a282b0e59071c4605615fa0992880ac3bc415e209d10d8446f9618320d1c89f2c479413751de585918384a2bcb0f5b07bd467961ef611e587ad8381a3dcb040107a082d0419f112e58852828f419d914e5870a835f414ca08d88fb2c304c1fc60be305e1868c23acb09150492855e43b4911658579837cc166609b306258212c2e49146587c38291c1eb609db05ad831ec1f761da58b98846922b4b1d250609466961c06099288d2c28041be20af10778826c417620f09056882502214b1b2506d647c961b360e128b92c29641ab11b2584cc82d7411311d2584698334c1519192587cd84e62224b0f5b07a34789620e21e008b12c292417ca0e128912c37c4122a0e4906a482b52204b0b33062547f161db60fa68be2c2b041ee21bf907d94771613e20af307f9857e414111ec5877e8217410b11ac5866d823ea258b0e150699832cc16660ab3069583e6c21091b45842e83da2268b1459051347516140209390650838e2228b0a8b074582ccc11660f4b04e58511618f20f788c22c2ccc1a65104585598262a3f0b0e03060182c62370b0e150474833941c2a0fa50654822642d0b0a8b04c582ccc15660d9b07958421627320f948f82c3b6c17751705850082eb413760fbb07ad8276c16b60afb0dd48216414320e190bcc45016122a08a5059283f3a3ff30b45067283e5237f308b305b944fe61ef60ddb0a4c457e61a5a0a488cfcc10041b420ba104c045be61c2a08e9067282a1239f309ad0696843e231f30a3d0a5c443e62bd209ac8fbcc28041de20af10568836c4128115798500837c417220f910678459e619620a488d3cc335c1b1a0b968e3cc31ec12f60f5b05ed8229c10ce1a088ddcc2eb410ea0fb5055a832d436520d1d07ce82a0a35730f5b05d887cc2397309db0753452e6187a0cec8c5cc269c3f6211f08f9cc3e34171a0d768d9cc3e1c148e0f5b04ed8369c1d4e1a088f1cc34b414111639855983dca347309f1040982124165a0b71070987f6626120d728becc369c144e184089ecc3ffc14360a9b049e82d8a23b309f10b2c8204a2db31ba90d6cc466410b112d98c2c8289a39b3040106d683f541be910d98616830fa3eb309cd04f88204c1b9a0a0905f9824b417660c5b070945966139a0dcd09744496616660d728e2cc2cc413011459876d8311a30b30edb067d4416613820ca104a045e661a3a0b6904a044e661c2a081306e982f4c1c251199850082eb41cd20a69094cc3474123209408a4cc280437520859050c825a412811b1986d68204c12da0d6d070946466383209ac888cc27c41ee20b7106448486610920a088e0cc27c410260d2d049687fa61412082d070946fa6157a0d3d068e477a61b9a0a088af4c24b423d119e987ad831ea23d309f1040983f34179a12e985048384c17e60bb3062d443a6122a0bad05dc86ea410b20c8305b485ea232d30b3305b5445a61e120ab104a0459a6175a0f7b041382a0c28d30c830c34c6ea410b2085d0bd4c37741a391ba9848a82ee41f311da987ad83b6c13760f87073d83ed42e620ea10578472a61f6a0875064182a0c13ba0f9d068e46ca614020827051383d6c1db60b5b063d82eec188e17488914c28041e8e0cc7056383d6c1db60bdb04dd83e1c1cf60ddb0ba44672614020da707d38219c1eb60edb05ed826ec1f0e0adb04bd85d2610ea09410b98861223a930a01045383a9c134e0f5b04ed82f6c16b60a47043d86e8230930bc107784412614020bbb062386e2615e20ea107da47626185a0d748ac4c3734139a1189850482cb41c25168984f88385419920ac905044522610260dab06cd835d42e13092d070946c2613620f088984c2ccc1b351d0984d983a6a2a130fb9048a4642614020df106e883b443d611a0985d686ec418251c098500837c41b4e0fa7043383d6c1db60bdb04dd82b6c12f6127088f8c28041be208a704d383d6c17b60b5b063d821ec24e11f718500837c41e8e0cc7056383d6c1db60bdb04dd839ec1bb61271857883bc4128209b10a98441c61eb60da68fd8c2f6c17621ca08dd8c3f8c17c60ba30431866c6132609c3068e47ac61e120941073d84ac61db60ada8e58c369c38620f5b04d887cc613760af08b98c37c4122a09c905e483c222a630ad10784464c627a20c128898c3f8c17c60dc30d18c2e8c1325123184318347238630df106d38219c1eb60bdb04dd825ec25a113d185f1867442ba308d304c946746175a0fe305f18270c1dba0d1c8968c3c2413a20ef08a68c204c16d60d9b0786828b41c251b5184e68384a26a30b330675475463c02155186d38784424a20f5b04dd459461d9a0a5e8d28c2044141112518500837c41b4e086707ad82f6c1c76097b064882a44114214e08cc8c28041c4e1b6105ed822841e760c908e48c28041be2082705138389c1eb60edb05ed82d6c18f60bbb079d877823c230a0106f88369c1f4e086707ad83b6c17b60e3b04dd82b6c12f61de1864882a4412820ec10570823c435c30949078444b861be20db10a70c284411e20989078447d8615061c21064146d861be2082705138389c1eb60edb05ed831ec17760f3b047883244152209890fd0c28441e1117a1875883c2237430941077882f0410e915a1850083b041b820ef1043a83eec13b60a468e50c21ec15e114a1876883c22314309150609864841806099306888314c182a0ad48c90c2eb41a3a0f9d043a82ed4129a0eb48e10c2eb418260a0307018347411fa09928de0c28043a820edb056d8331c21820e2705ed83cec19220a91070883b84128110c185d682a0c19060cfd0501834723a830df1069d839ec19220a910488827841e11124185d683af4167a0d1c8c20c2eb418260a830641833f415fa0d1d06018264a33030df1048a834ec1cf60f0705138324415220a8304f082b641e120b49056a44c0614020bad0534839a4380111018559827ca3c0309150609830cc1c6609928e00c347428030941056382f6c1bb5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40104f8838541b5a08130c958320410c20a61070083c0417e21d2b044d8326c15360e9b0599822cc156609b30785836ac10d609eb06cd8342c145608ab04b583cac1b160999074c84cac139a0ecd070984aac1f5a0cdd07ae821a419ea0b53051683e5439b20e3506bc8243225570e1506d6833b41b520e6507ca837941dca0fe88995c3d0c24691d2b857183d0c2d65192b86d685bcc20560b3305458226c1d320ce3046e84d4a20570d330579827ac1b36040104f8838541b5a081306e68273414120e1305f28612c19360a9b074d822cc156609b3051583cac1b160f9504cc83a641cca0da904d4841f419d9184b86718248c26a51f8b870a8204c189e1715054583a2c13160d8b0599822cc156609b306cd828ac1e560e9b067182b8c1a860cc30ce94742e1b5a16f30d69835b429c60e99046e83d7419c6089b059982bcc1b3609f1070a83734139a1c9d050486c6417ca16dc8b79c100413e20e1506d68204c13aa0fd5076f82c0414da16b3044d8326c15360e9b0599822cc156609b305798366c1a16096b07958362c1332086906618243419120d7904e68564a2d670e1504098338c15c60d430661848cc10d20999054583a2c13160b33045982acc1b360a2b07958674a24670e1504098242c1a160b0b0599822cc15660d9b0595838ac33a70e1306a983e541b9a0e648d69c734c25a70ecd079f4734e1d9a1353074d826cc1b16099908c983a6226a709f1070a836b410260ae307a18350c19860dcd0676827ac17d60b330559830ac1a5609f307cd859522b270a090e2a8384a2327040106d68204c1ffe089b064d8266c166608b305d9834cc15e60aab06d5821ac16d609eb058d825cc12d60cf30a9a831d419da0da907a18267417521d4304c0837d41a420ce9079082c84185a0cf509068323229c70d8b0cb1826cc1a860e9b057146d8e1b5a0e990801823742fe91963840982a2c1b160b3304d98366c1d360e1304918338a20c709fb07fd850522f47040104f8838541b5a08130ca1826641d320aa90ce182ccc1a56089b0f4e8338c15c60ced06a1837ac17d60feb045982acc1766080b04f983e6c1b660e1304c08354c12a60b21069083e5414920a8905044670e1b5a081304f5833b413060b830f4e8326c116609730455825ac3a8613438766838d23a87090d06e68334232870dad05458362c166609b304f583a6c3d3a0cec8c21c3d0c1d520ae3082e82662370709f1070a836b41026157d0599835cc15160d2b0a3682dc41ee21003046e83d741ca20f330659822cc15660e5b04f983e6c14120f89042483e541ea60a6507094400e38fa04008ffec10041b5a0d730545851b42d7a0b7107b88266419da0b210660873f61fd6098105d9836ca21fb0a8b06c582ccc13660d33057986fb22afb0401069982bcc2a6a08f304d98362c38fb0999074c82aa420fb0de904c047ef628ba0eea8bdec3d0c15c613bd844d8266c16660bb3069982bcc3db916bd86d68226c28da08dd0671452f613e208cd0409442f61b5a183d0599835cc11361e9d067682fac1fd60ab305d9870f2347b0dad07ff84b52387b09f306d9854d2307b0dad069982bcc13d615350676833cc3d3a19dd85d98266a23bb0d510be247b7619e615348b6ec204c1b360a5b07a98384a29bb0fff08ea4637610a20f70886ec301c23ca09448baec35cc11e60b3304d9827ac1b16129488aec3e9c1db610490ce44697620921b28892ec27ac2e3a0bea8a2ec2acc15360ae2882ec74241b151f9d871382f6c1e751b9d883882fea273b12d905cc476761e8e0f5b07bd82162233b1c9d04d647a761b5a081304c18360c11c51c9d86e6827343819189d849882822213b0d33065985c7616660ab304f9835cc19d61a2c8c8ec37c4122a0dc907e483c22343b0c51050444876122a0e3b059d83d6c13b60da7044386db237db08f30a9a44fb618a21ded8698826022bdb0b330cf6c35cc1ee111ed897687bb61c2a08b906548429225db0a8b06c582ccc13660d330fb6c2bcc11e6126c8db6c780415a9136d863c82de23adb089b04cd82ccc17660d330579833cc24db0f710aca82dc228db0401070a835cc12160a8b07b883a6415320cc10b16466b608020e1506cd83e6c18b60b33055982ecc1ae6090b0545832cc17e60f7105b883a6415320cc10aca858b6117208688d16c44641359122d844d854341535142d867182b8c205b092306a18384a2f9b0af10fbc85e82279b0a0107a382b1c1eb60bdb071d83dec1bb612cd8548832441f321059042c443361ef60cfb077d83d6c1db60bdb061d831ec1b0e0da7069d83c1c1c8e1e0105488324419060a830970870843141138d8791830b41e6a0f0c8cc6c3d1c158e0f5b05ed84fe2351b19910e4844a3616b60adb06ed83d6c1db60bdb041383e9c158e18408e86c2f342e11150d859982acc1dd609ad07e682f343819120d87298200a381b09f1040982bcc1b3611888ffac579416b517f5867186fd61a660b33044d477d6122a0f47066383d6c1db60b07073d84bd62e620ad48e7ac27c4102609eb05f582ccc15660ceb04f983e6c2aeb09ad07e682f3423111e758f2a838522ceb0fff05458306c11320e9906d4838f220eb0915045283f8a2f6b1fc50f0046ed61e2a0c9506ca856d6273212c506cd8316c16660bb306b9872d617e615348a5ac33ac3e6a0eea885ac3e341a6d1f35859982acc1a660af307b9854d6080209f107b882dc41ca20d510b4a448d6198608688e1ac3d1c198e0f5b076d8229c1f4e1f648deac2e741a3913d584d6834b43eb115d587f0828c43b8911d585458306c214a0e3d04cc44b5619da0e3d0a6ac27ac16660c1a886ac385410ca0a5107ca825c416f20d05063c4655616e608b304e5479561f4a0b588b2ac28241c260e650e2ac2f941f29145586d485e5411320905063c45e561b5a0da907bc82274133115958200827c412a20a510b4ac260414620a08894ac36b425ca09988a4ac74541c291895870a83314138a08b68b8ac10041b5a0e290c8a474561b8a) (ReplayFast.packedGroup 6 0xba505b283e5413262621052983f9272430a8b06c582ccc13660d330df64b8861ea20ac3057c4988613e20f8906248fb0264430c1304c98288c1b4609e29a10c27ac17d60feb059982acc17660d7304f9836cc24d927c187ad838ec15212bc1848a82eb418260a7d073e82a4c1d260c770441820a4114a1a8c9f60c27c41c2a0813079683734139a1625050448b06770204009e60c2ccc15660af306cd83bac588128c1848a8229413c520c1852887abc1ee12f418699832cc16660ab306758cd061f36224104d64f5061f3609ad04f88204c145a0e2d0ff44c5061fc60d0d06538336c1a8d36418654879d24c8309f1040984e642ae93241855986492448309f10ac48204a588313990c8c4d10613e20d33065982ccc15660ceb04f9826b46f030fcd0f1c49e061e9a10f69dc0c2dc41ee20b210660826027b031509087b4b6061d9a091e9ac0c63e41b592581894b836b273030ceb077582ccc15660d3307b98bc026d030dad0754826641e3a0b589940c4ebc1c9a0f4d096989402690309f10699832cc16660ab306b9827cc44012f01820083dc416e20d510e2c4ac061e6209849980c209c144e0f5b076d83d1c5001250184f884b1427320d9b062d82ccc17660d7305f9890041c6e0f0f1100c3dc416e209311a00c3944141124018a9a87ffa70030e8907e84a00619f630018dd48429c10b11fff8766836da2fff040104f882454375e0f550bbf841fc1d220ff1076b82f5c186e139904528366c2bda0d968bbfc27c4122a0c09048b8225c1d2e13990452834941b360a67067382ccc16a219ec883fc27c4122a08130f5f82a941fee0f1f04cf86d5c10bd1ebf848a872fc1a9e0f250ad7472fe122a1c3f044f82e7c18be12c509cc82294144a0d2506cd83adc19de0daf0599835cc292d1c3f848a836b42fde1adf0436825b411fe0877051283c941a4a0def07678457c14dd1adf848a836b4223e0a250792834942d5e1c5f0636835b41cee0dcf06b78457e16a212ed07b885f9c24bf184506b94717e200e12c509cc8366c1736085b062d82ccc116609b305d9835cc1896094b042582fcc38ce153505cb834dc116e1ee70e6b83164166e186f0de083cda223f0dff06bb84b1427320d9b062d82ccc17660d7305f985e9a2fdf0915045285014124a0c2504cb828dc1bfe08ff07b78307c200e12c509cc87b9c1b360b9b042d82ccc116609b306258252c10961cd7062c824bc30de1bc10557461be1b5a08e90a93839742ce91baf885784ebe1d9a0cbe8ed7c5194377115af84c78313c200e17148f57c655411f116af875783fbc196e0b5109cc87f641ee110af86f882eb4182610f7065283a94134a0da507738279c1cae095704078227c173e0b13078984e64258a0d9b05cd83e6c18b60b33045982acc17660d7304158232c17e61535075b8713c376e1b4f85d683f8c17c614b7062383b6c144e0c83054183b7437a91c4f850082eb41e8e08c7056383d6c19b60bdb07bd8301c1f0e092704538241c1e4e0ddb043a83ed41fc60be3062e82f741c460a23053c821e435ee08cf0bfb833bc301e094104d083a841889180f850083f043fef0dd105fc45fde08020a01070283a141cc60ee9055a826041a8209408d7bc28043752085904b482684128110f78609851dc1e8e0cc707ad83b6c104e08a707d3879de19060a8307f182f8c38ef0f930ae8451de175a1c3707ad8369c3d6e1bb7855383a9c1db609db05138291c39511eb787f182f8c326214b709a28320a296f0bad043a84f5c1f691f378a9b828022e6f0a0107a38331c3b5212288a9bc3a9c134e1d4904ed82f6c148e087b0dc4470de175a0f870453821d41f6a0fe305f184f5e18ba0bdd068e4575e175a0c1307d18318c336116d7857c83ba411a209808e6bc36b419521b850a6e829641e3a1e748dabc3c941e9e091506d682294144a0d25055b823bc135e17170a4b835cc16e608f30599822cc13660fcb04f58272c1b1617950f73833b4252f095d05ae83a12292f040107b882dc412a21dec8b8bc36b41a660f3306d982ccc11660bb3054583b2c10560feb0bca833b413d20e9904ae83a122fcf0fff0f73838f418360e1b0599826cc3ed91ee7820083a6413320ee904d48260229cf0c4b052582ccc11660d33057982dcc24d91d67866384c9c2799196785ad8376c1eb60bdb0563859a224cf0aa104a04719e122a08a506928399c24da0ae68bd3c100413e20915093682dc41ee20f6f07e28307c1a620e310d0e82602294f0edd04814629e12620b708853c2804175a096906b484a62264f0edb073d864722a4f08e905ec4649e080209f1044d8266c16660bb3069982bcc19e60a0907b882dc4378f0c510e2c44f1e13320ea90200836b413320e99055482ba419d214068e63c32cc13160beb04cc83aa43ff5174786098369c2a8e118704c94551e1be20bad0609831ec16f609fb07fd8369c18ce0f09072c8264c1c061d45049c834641e920fdd07694461e1c06106307ad8209c1906124104638331c19b60edb0403837ec1cb218068e83c3d8429c915078200836b413320e99055483aa413d20ee90a03c73f419d918078701838e2200f1685070a47fee1b5a1003067646fee08020e1506d68204c1ffe1f9b0c218656c3d760a2904948259c1a021715054583a2c13160d8b0599822cc156609b306cd829cc1496091b079583a6c19c60ae306a18384c1aa60f95063283b3416fa08e107ac47aee357610ba8b5dc24b41ea51abb876683d5a25770ced070982fac31770ab307cd442ee2ca21d3b0a7186d8c26770ecd040b474ee080209f106d68204c32860ced04cc83a6413d60deb05f5832a4166608b30559835cc1136088b04a583e6c19c60ae306a1838341c260f7106a98394c164617a30430831841e020fd907f44656e1b5a0f6d04768225c17ae0d6d0ca1842f413320ca90bd147e6e3f161d9b044b82f5c3a151d9b8200827c41b5a161b054083a441b2209010e958326c1d3608b304d98342c1156096b06c5826642656090d04ce84d0a2c37))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x196904464bb6645b20d4f07ef852d427aa32d9877a832fa45b3040104f8836b410261bfb061e828f47f320e81071482204322a0a8b04c58362c16660ab304d982bcc19560aab06d58366c1dd608f3074d8f344116a13d507b882dc41dea0e5104e68383418ea0a0907098238c17120e53067a4fe6608020dad085e8375417aa0dcd1acc82ccc19d62a9909ea4d66613e20af306d5828241a5a369905b88aa6451d1369984f882e2416ea2a99877a8297a65330ffd067a48a661b5a08130699832cc1b660b33055982ecc11360f9b07f58d60415c60ce307a18350c7021231987a1833b27a330c9d06764b4661a660eb3096282ccc13660a8b076585374199614549b0cc21dc1b1a0abe9d0cc3e1c224a1b38990cc3e34131a0bb69e0cc3fd4650217fe9a0cc272c11660c9a9c0cc353470912819842c8429c1f31201985798366c58812fe9860983134226127e984d6827341b9a286099f4c27cc1dd63d409ef4c27ac17d60b330559833ac1f363ab098f4c32cc22022f409f74c2d4471d12ee9870c834726dd309f10579869443b892ae985d68320c3ec214a69e74c362423b12ce985d68304c11a637709c74c3dc451d30d7307b982ccc15660d9b077584e6423393b69857982fcc16660bb306758316c273209ac92b4c28041be20915060983d1c118e0cc707ad8336c1db60e3b07bd8341c104e09270453828ec1f8e0e7b058883e6419422aa909808d6a412260f65062983c241e06091104814d6a61be208e51a58838241e060a3906884faa61f5e0a6f04fb852d444521cf89554c2eb418260aed06ee83f746442262907814e2a61402091507a38231c198e0ac70ece83d6c19b60edb05ed838ec1ef60b07051d839ec1bb60f990c8e82c4415aa0ca1061c8c9224c530f9304f14e8a64ea20cfa9514c52d441e222298dda8385278530c1305a38369c2b4a09929c14c3854117208989814c2a2c13163fc9859982acc15e60d9b077589902579308c305a18ae4247930e1506be8299416b135c98699832cc16660ab30675827cc1f3626409764c409419b136c986b983dcc16660ab306cd83bac45613cc9870a83c54192a0e9506ca84e64258a0d9b062d82ccc17660d731da4c2fcc56930b71102483dc2469309310afc835c41fc2254985a08260272930d3306598c52616660ab30675827cc1f362c409324c89c460e20d5510b84c92614020df104a08270416220b4906884e12644e230709424c276414b13049874e8b9824093040104f88629c378e0a0893c4c42941fd13b898200838544f62100709628d22416660d730765834ac62120f9504a884e6413020b9b0774822cc113216750415825e44b0134898200838541f960d9b09cc88f441f2a0b2b0795822cc156609cb07b98c42412a20e7104c083ba41132097905424c4260802097106988260413520899058282de25413040106d682bcc1de609f30599822cc15660d73054583b2c10560cb304658f3c428aa1a3d0a6e82d7412ba09a904c0834c412e2097906c24c7c611d20e1507c682d4454620f7111e8835cc10ca0b3312e84f3c61b5a0999074c87b9c1b5233b09478c3e34296a20f184d68273434721f589bb8c300c13c60fc3068e4adc61c2a0f150ada48dc61f460a449eb8c2454114e0aa707ad83b6c18f60f07097a485c6122a0a550b98877d438f1267185d683f8c17c60fc30918489c61376087b07ad82f6c1e8e0da704d38682260e318b9057882ec43ee21c090d0449ec6200e12c50f734aec637d20bac99d8c36cc13d20bb307f5833b26b63180704c9496c61c2a0fa508038541a63630a0105d683e6410b20c19040c85e627563081304d6827342e1122b189cc8204c3a1a09ac9a58c2eb41ef60ec70f624a2c611960dcb0a22482c6600231309f98c27c41c2a08130dc282b941dca0a5905048384c3a0e0e3e9a98c28041be20e6104b083c4262630bad042c843a436892e318e7c8d10419d6349107754a8c61c2a0f15064a84e64258a0d9b062d82ccc17660d731018c2fcc24d93fd186f88304c199a0acd06378208c628133d18e5c83f8a47a33291070a4f74608020f7109f682dc24ba309f1057983d2c1f960a09071885be410f212ed1a88839e4113132d1848a88b46114a27809e68c27c41ee20b7107288486271a30beb054d8fd4261a3122d0e7a8fd466b020ae297a8c2b6c2f6a128c93a8c3b6c1a753b51850082eb4106a0c3505da4f5466ca2089b074d8266c166609b305d9834cc1b160cf31e504d946122a0dad05718338c1c860e9d04618388c1332175d06fb8ab841ee20b7105fb8214418620fc5086e8301257230dad0409827ac1b36381096c8c245416aa1e010dce83b6253230915072a87804342a0e389748c27ac16661ffc9348c677419e53a91847882e141009329187ca84b141a560f2b1a48c2ccc15660af307b9849b26123081304918384c1b360f9b062d82ccc15660bb306b9832cc39692d1185a1890426a230e1506728bf827223091505b282f0c1009211184cd8d84417660cf29b08c629c324d261186f88245415aa0e4506b285e82782309150499821f413c5241184618e0461c26092306764c04643c22be109ce4ff861e460ce297f0c3e54258a0f2b0b1c8525a57c30bad079e89b8247c30e3b079d83d6c17b60e2707a38369c3c0221e185d68220c15060add1370c26f41a393ae19cb08245255c3081305458362c166609b306cd83a6c15c60ce305918228c1c2609430ca14dd86122a34a106094ed861b5a081305718338c11860b4305918228c25753961872a82d5411aa0cd5090e822425cc308dd06764d98617860ff89330c2454175a0fff060e8345c13ae0d7f067f824cc1f722bc09430c27c44f4208129030c3bcc11660e5b07a9847624f430a2d071684ba2574309f1070a83734139a0a090670898841f2a0e6504d48234415813ea187d283e525d431cc7075482acc133209f31c904ca861ae60a8b1e50c3a64458209989a50c28cc106609929c50c3854122a0c1307ff84f1c2a0e08af05f78205415aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x292d850082454175a274d1dc683e04103a0b4f0499822945a323bf507a6827d4105229cd05fb8a3341c861075045383a9c134e0f5b04ed82f6c1b0e0a47043d83ed415e20fb1075a4a73613e20e1504098ec3415160e8b080382ccc11660ae5077282bcc1b3609cb05048b8841c2528cd94588451415661eed04cc8c4343479274d850082454175a0835061a82f7c107e09330452827d4122a0c13168c8efd41e9a0db507c38311c148e0f5b076d8276c1b4e0a27075383f8c4f1a0d2f055c82a0c19060f930cd249e36370a270c9dc6c27d4122a0bad06098b23410860c4304f68344c17fe093314608329c154e0cdb076d8271c144e0fb9077e82a0a791b0f4d0f9b4b236122a388d1046828da711b091510068265c411b09331f86c24541f7232d09b86c8bd41229270d93068ec36080208990f7682664347a0ec3188682acc1b9616d714584c4361c2a0f8b072583cac61720f949306c385410260a8b08038451416660de5056187c92481b091504148af6465a20cbe9006c24541f72091504148af6450e93bf5870a83c542732100706cd83e6c10b61eed04cc82ccc156609b30d1e8312c1d9608cb042585e5439ae0c78917ac24cc65a13cf5870a8204c370a2375054583a2c200e0b33045983b9417160d9b05258296447920e1291bac10041c2a0dad1e78822643dda0ee90d1e826041e3a0b61066c8312c14960e4b0599822cc15660f4b05958372c28aa0f94943ac542465a213ae903ac2454175a0c13053e839f413ae0cff04998229416060827051383d6c1db60c7b0b9886972436b08a51a9c4fad6107a0fbd129a83a34136a22b5147c837fa456b28f905ff828dc19fe124107a38331c158e0f5b076d82f6c1c760e7b06ed8b654125e0cbf196c832a460520998929aca4d451f20bfe949ac84d451f20a36909acb8d451f20cfe971ac36b41026124107a38331c158e0f5b076d82f6c1c7609bb073d8376c53aa098306c1839dc1bfe0f630b9889b5411360e9b07f782ccc13660d3306c587b9a53ab28f9048a835dc2e6226d507dc8cb524dab0df1048a830942f9932d584f88385410260c1f04fa8b65415223cf1065f824bc1ac20a8b074583e94195225b10dc282ccc11660ee505728459417160d9b05258384c14120a590e834d9561b5a08131dca8260c17060f83063683e3416a20f7105b9822cc139608ab04b5833e4121a09a909a14ee564f0a299507c689652472b0d9b092c8e2125b2b091504dc88e124b2b0fff193c82cfa532b15091f4a4c65625da14e71fd24fa566d2a3525068f4da56122a0bad06098c854183a0a1d053e839f415260d1704eb833fc12660fbd07818209c144e0e2707ad83b6c17b60b5b063d8311c1e7609f5069f8c9e414020e8d0c8e8324415220fb5043a8370424cd3215848a82eb4182624e5070e8247410860c43044982a5c106e09ed068982ffc12660fbd04fa8d7941d1a3279045f4d7961dc625e584538329c154e0f5b066d83b6c16b60c7b04e3834ec144e32e585418647419220a911ac283bf249cb30e507c68c9e41c7d30e5848a8bd9412663f8497b2c100413e20dad1c32820f41f1a34210976826641d320da904d4833b41bd209810699832cc16660ab306b9827cc1ee20b710528835e414120f8911e84e1967f0a372507c68c9e4161d3fa5870a836b41f4a0ca90f7688f445b4a09991c12868f25b4b09f1070a8ee2454120ae5050482944614a0899054583a2c13160d8b0599822cc156609b307a58272c1e5608f3086a4c296120a088505bc8655412e13725959283e3464f20c169592cf4941f1a3279046b4f4964a4a0e5f1a92c3e3464f1252592e2838541b5a0f8d1a1084bb429ce327906178bf141f4a0ca908f68381447a2099906768e096113a30249412c3bd451e1302594588c2e415660f8a97e2c27c41c2a0dad0777830bc4af23cf091e2c2454144a0be30aeb83f8a4b8b095904fa8a3c4122a0ef507c682d44788a0f7106b982dcc1ee60b33045982acc1a660af307f982dac1f660a73051583cac6a8a0e4d087b83d54144a1bc107778fde4165d35458200827c4187e10d906e6828244c4209310afc857541cea098104468203457413c4586cd83e6c18b60b33055982ecc1ae60cb310184fe163e7232d91718832fa4f0b084d15fc4ee1618260ffb06d38d6c2470b191d0548832446b0b0a0106f883b8413c21fa104a04861614020bad041a830d4146a09f506da83e1c188e0f5b076d8f0a4144e0c829c42c100413e20b9b07cd8316c11660ab305d98202c19660bf30504838c412e215f904a883f841301290597fc8d724292d2105848a8208c1a4a0fe29b02c3ffc5409260584718227419c52a058401822d41ee9220587098250c19d92c05997c8d60417d60feb055982ecc13e60db3187c4bfe61ae63fc907b949fe61b5a2d1104094afe6684220f899fcc2eb4197a0bbd068e4b7e63c020da707d383d6c1db60f7b06638c0027df30ef5059f4bbe610f60bdb04d349be6122a0d250452822da65f339b910888c1e413d60ae3059982a2c58f128f985c686fea61f30d8d15a4483e66b0230789fbcc385419ca31f09bbcc27c41136099b059982ecc1a660af30679889e416e1257987d2847b4195223d106768226415ca090515048227441820a08993cc3bd45c61227987188f74414112c7986d6826641d320e9d17488a4e260f30dad0409875b468420ce305718230c16860ced046e8248c335a0e129adcc2ccc1e960c789cdcc36b41026211105718338c1e460d2306768250c1c260d9b07cd8316c16660ab305d9835cc19663b48985cc36b4153a36811424822626e733b6915a449ce61ef60afb07ad8276c18f60fbb0b9883bc26a732649048a494e613d6314905f54a4e61b5a0ae318248338a7c73040104f8838541b5a081307ff8384c1a4608e307a1824f41e6a0e5d0646823d42dba092105c483794182127d9848c86ea277b308b307b54af66122a08d50ea848f661a460e129eecc204c15c60ce306a18779273b309310c53838b41ae6) (ReplayFast.packedGroup 6 0x239494d9c385410260fa51459832a471660af90772829641c260b931b204f2ce16660ab30675827cc668138b38ffc8385251670e1506628fa8241670a010dd482164636208190663825041db609c104b483e9c4ad238a89299c3dec19f60f5b076d83d1c2fb13e3384358c52418d5363387f18bbe41de13a338555836ac18ea0d7505ba827f417c20c830fce8324250670cb319208c7a240670969040c825025fa7091507ff83ee41b7209ce95e9c2634177d33d3842c83e641ad22ee896e9c304c1b6a0f8706238291c63a70f5b076d8276c1b4e0a270753879da75a73b5107c38211c188e0a47072383d6c19b60edb04ed82f6c1d760c7b05bd8381c164e0da7065d835ec140e0f07051383eec1d4e0efb064186ea410b20f69192983d342e620ef106fc841d264a70c1313c98264c11a60ad30fc282f8c13c60e4d077c827e41c8a1225043849e4e1be2091506098244c16ca0bc31e0883f8c1c9a0b4d073183e14108a39111c0082b526d270ecd069f49a4e2e623c8c9d49c3d3456f92a938cf28251265270ecd056748a4e32ce3493076683eba6927330105418320c18261d67140c859a415f60f5b04ed82f1c1b4e0ea716748264c55d20f931e084944e522609149c89cb78c187d29138792843da62270915152e83c9421692e1386f883854122a0fff078c89df46bc60b0905078387c193e0e9f07cf8317c1d6e093304e283ef413ea0f8d11f183ee47c7923e38a5a8347c5bc70ef509ea4d78e1c2a0fff1e718274c4dc60a7704e283ffc504a0b3e9371c245412660d770a4a8cb6451e13ce3870a83ffc44c60b4f041f825fc13fe0d77067f82ffc292a3163078a8325427320f9b05598731c107a150904fa87ce4783131638f9c8b98c6cc60bbe9731c2c345db13663865f8cb64185a2ff9084e8dce244c709151cd1835141a4a0a25070a8fe8c4df227a3065b4fe8e7b460f8d12d18faa24f470fa506548b4644e463cf506db4f68e1c2a0fa513918d9524b470ef507d74e68e1c2a26a307db827141f1a22291412838fa4d472aa31d51c3b3411ad2aa387ff8d40c764634a307c6829da694728a3185183e3418ed28a387c6825da61470fbd1b9183e345e4709b7152e4dc8e1f1a09369391c32a477e93b2387ff8e48c14ee093704db825dc18ee0fbd152e4e48e1c2a09c5171183c54192a15b49711c2eb418260fff18ca8b40c75860c1d053e839f41afe0eed073783ef413ea0a0105818209c184e0a27071383d6c19b60edb05ed831ec150e0c47055383cec420a3c7d0c8e82a4410ea0dc1069a4eb0e122a0dad07ff88e0c1dfe084f056f825bc6486083d1e2e8731c1e8e0cc7055983d6c1db609f30605824ac1e560f9b0583839ec1f4e191d087e8ba84370613c70676822bc24ba0cb91c504c90e78860af514784f10e14020bad17018e864386a2671045383d6c16b60fb5043a82ad4196a0941049a8347247070bad06098ea0c1c3a091d04218310c13da0d13183e8378c13ea0fbd12f24ea0e13ea240307de8d20c1bee0baf1ec04d20e61063d811c41ca3c451070ef505874c20e1402091505d6820d4186a0d5f06da83ee4430a0a4705e18cf425a070ecd060b4d40e1d1a3e030c4a87ffc4452365513014f80e14f226029701c3ffc48060ebe9301c38543ffe09c507268a8a4445224031a01c3bd4187d240384f88204c21fa39811a4089fa45e020d73059982bcc1fe60f0b07a583f2c1b3608791e7e83cc41b9a09cd1f60828241c260c4907518ac0275fb0915056a8291423ca0b069e7ec100413e20dcd050489884126215d51b7482604155227891c1449df618e2205d17de4adf61be20c1307528269413ce0957064f8b5b272fb0a0106f8824541cc20961123e820a41121267d848a83ffc109e093305a7489f615ea13d49e3ec24541ffe0fb906bf491f6122a0fff07dc83c5a60fb091507ff83ee41dfd2fbd992e8faf46d7927bd86f882d241a920c91057887c141a752dbd86f883c2418f60f5b07ed838ec1bc20a909f5ec3b34161d2ebd84c68223a6d7b0df1048a884f41fce0b57070f83d7c107e0baf045283ef41e9a082907dc827d476a20f8706238291c1eb60edb04ed831ec1a760fbb064883bc415e209490a50484f64c7a13ae9f1ec38541e2a0c951e0c498f6122a08a50499887741c2e0ad707df839fc18de0fbd07a68c77410520fb904fa87cdc1fc61b4f07e183d1c1eb60e3b064383e1c152208750ad0834d263bb0bd11fe8487761be22add04848345c152e3add87de8e97255bb0df10609883741d4a09a504ab8327c1f3e0fbd1eb64c37611620a48906ec3ef41e9a3b5d1d2e820dc56b93b5d84fa881d256bb0a0106f882eb41826084305b7841d4114e09a707ad82f6c16b60c7b043d85cc448b93a5d84fa8fc3254bb09f51ec04c9761ffe225d876682cfa78bb0bad045e836f41a39245d857883bc41da20dd108b4481761c2a091505d68204c1ffe0cc507d2832a4583a083d0e638266415660e8b080383e6c11660f1504e58d8741dfe0f1706eb8213c1d3e0adf043f835fc13fe08a507a6822f41b7a0d1d07a38331c158e0f5b076d82f6c13760e7b06ed85cc41de226d5042882fbc15f20ee505618384a6c3b3a1d07de82d3a743b0fbd041f825fc132e0c5f1f5a4b076122a0fff11768385c15ae0e8f07af821fc12fe093304528b46477ea0f4d04fa820a43e6e3b0d07f182a2c1d161007072182ccc116628cd057982e2c1b360a4b1f9848bb61be20915060983ffc5cda0ea504d28279c12ae0a0f070f8327c1d3e0f9f062f824cc114a3d6d87a68b5b613ea0915041483ee43e6e0ad50da784494160d2e6d848a83ffc565a0eff078b8375c109e0adf06bf827fc114a2d191dfa83d345d5a3dad0414845743e6e173711e282fbc79ea0b3e9ed6c2bd4122a0fff04148e064167e3b0d075f8263460512ead848a83ffc19aa376106d383e9c10ce115d07ad83b6c17b60af504dd82b6c12f611a5075f82634761a104519f44acb6175a292d060e828741a2e0cff04fa83d3440e9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac707ad83b6c17b60e3b073d8376c5b2920e787ff8fbe27ecf098904184bd9e53660fa5065484db276cf0f470d5c87dc266cf0a01048a82eb412662cc7076a820d4186a0de707f38355c16ae0e0f050f8387c16be0f5f046f8337c1bbe0bdf05c0821041bda0fed1e6383ee413ea35a69bd3c40541be127a7848a829541aaa17311eb8825ec382a2fe89ad3c2454414e0ccf043e83c947d8d21a7848a8304c14aa0d550b988f5c418f6097b05f183f8c1eb60bdb04138219c15061c7706414829e122a0fbd19e3835141eaa0a2504528349415de09b705d78a49c1d1a0e4d1ce34a49e1c2a0db5062383b6c1a760a270541825f4404e082f045c83e941952357b0cfc82a441a660d6117644809e15fa0e5f10c28357c1b1a35c90cfc8a412678f2dc704db8f71e1e9a2dd296e3cb74c438e0e8d1ce3c357c506628e912434871e1c9a2dd29f63ced4475a60f87062383d6c1db60c7b0c8e86602798f0ef5072f4b31e6d2624c69a63c3bd41a7d24c787de89d1c518f0ecd071f4c31e68020d709063c67e41e660cb31fad8a0ca4e8f091505d68304c400e0e8304218310c19260c97054b83f5c106e0a4f06cf8277c18fe0b7f04f68344c7c0e09f51683825dc60fa308707718278c1c9a0d4507aa83c94144a0d2506df82f3c103e0b6f079882d44530e0d71092f867e2530f0e151e2284e646caa08b9079c838bc195e2c87077182a9c1db61d409643c393467760dbe9243c3854138a19f917804c21e114e0ca7055383d6c19b60edb05ad831ec138e0d3b05138c01a5a0f0915045283d3420ea08a707ad831ec4d253e07874683b8c114e0ca7055383d6c19b60edb05ad831ec138e0d3b0513827d4600f307d19724801e6b161abb099d852f45b0233fb11fd4afee1d62190899fdc3b341a1d23fb926d8a7ec4c56150904fa8dc343ffd29fb870a8245418e2257b0746836346c321a7904af8285c137e0b1f18898271413ea0c3f07dc843dc1eaa0a250692827bc10de2d731b2a822e41e720a2f0de083cba6af709591709495ee731612d304fa8f9ec42f70ecd049f4f9ee6cf63aa31e5d4d9ee122a0bad05f38285c48fa3cc919dd8239c1e4a3531071d834ec1e7623e107ad83b6c17b60f47067d8389c28d133bb870a8271421fa14b51a408bc044fd20d7305b982ccc11660af307f983c2c13d60d9b052d829cc7fb53cbb8b28838547e760d4504e282b142a12229319494fcee122a10fd0a5a888a472263481178089fa41ae60b730599822cc15e60ff30785827ac1b360a5b05398ff6c2a12329307928759c32ce16691d1583d6c18f6191d1fcd82f8478353fdb8200827c41c2a0dad040983bd47f3609cd06e6839d412ea0e13050482f942d760aa31cec820441fc20ea306768203413020fe905d48477470520ce0926dcf8ac15ea292b06388e62c56b53f5b845982acc101609f307cd8f56a56b7255b1cad83bd411ad3d5b861689fac1cea3f9a92adc3bd4182d395b848a83fd46432205b06a283c94144a0d25154c8d00c4b460b51077a8a72c1a660b3306b9835c41e620eee902dcbe6c68053f9b9075827c25f370e15077a830b446360d39068a8a66c14be0acf14e589fac1cea2c9a94cdc659c1c2a1d671d15859a4185e0f5b059c831ec1b4e0b2f0c8e8a8aa593709f10799832cc11660ab30405827cc1b9a0a090498857e24e3704010439835cc60960fa0918dc24541f72093f052f83cfc55d60be1073a89fac159e19670eb38e8ac2cd20f5b063d8647478370c91049d834ec1e7623e1066d83b6c17b60d7b067d8389c416127eb84f88385433f209c5069983ccc19660b33045982acc1ae60f6b04f9837341412093106b88283411192aeb84f88bdac33f20f330659822cc1566080b04f983e6c41d70dcd0c4e8fb025ed709f1070a82b3c32ce1d670b3483d6c18f60da70c8e8a8ac165e286b078a84e641b360b9b062d82ccc11660bb306b98202c17e60dcd17658282470d70a710afc4a1ae080209f1070a827341b9a3eab0504847641de60de507fe822cc40c2088b04a583a8c15460839051082fa27d570401070a8204c126209e505248202c18160a0b0705822cc156609b305d983aac17360c8b05a583eac1ab60c7507098ca641ffa0e21079a820e41ea60ea305f44a4ae4c560ef51d2e836da7c571651096983b344455262b901583ada745725330b6c4a8ae3ec212d91059488ae13ea0d1f17e54b0ae080211d90498829241ae2082112a4480ae122a08a51d494bf2e1fea1509048a824fc479622d106db48f2e122a0c7107c68a0cc53960f2518e54a72e33f20ace98e5c659c182e08d719654bb2e13e20e15074a835c412621de89965c100414020dad05d6824fc51d22833061f836dc3ace10d90b34894e4409613d507ad833ac18f60b330c8e8e8cc166a0e21079a8260419da0d41058e825041a3a27d9047d83bec19b60bdb05438391c1a6a0bb49c25c27c410221de89825c2d041ae1204b8200838541ba60f15074a84e64173608b3040588d2423b12d8b871082dd26b170e4d14c58e62e1d9a0d1e94c5c24547f660fb90200838541b5a220b0514838a412ce0b6707cb8315c1fee0c8f04c78313c1cda0b6d1e05838dc138a320b070a824541ffe09f5152e83d541a1e0f8d18148e82c1c7a0c99079c822e415ee1bc1047b4e82e18363cc1050d4c82e1dea0d0e9105c594458153c0b90da824525817040104f88245454ba0d4507aa82894114a0d2518f983a4413220ff1040483b5c17ae0d9707ab83bd41f1a207294f9c27d4378131f39cb98b6041d9a0a3f13b982bd4102e0f3f049f8235c182e0db707d78c3cc49ca0ead15184c3ce1c2a0f39045c82cbc37820c2e93b9c205c1e7e093f06db83ebc1f1a3ee896b9c38541e2a39b309cc4e5ce26760ecd051f8247c1f5e09f106db83bbc33f20f8d05a8834cc19660b330559835cc13e60d710718877a240e736c906b84fece122a0ecd1ad982ee4159d3bb38735825ac166608b30575880625b673a5d07334d6ce13ea251305674e6ce1f9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c0197a8821645bf22532aa00c27cc17e60ab305d98e344569e0c5b1fff5c00610422d8aa800c245464ba0fb912df4fffe205a3ef697ffc38541b5a081307a18350c19da0e1315c882ff41bca16ba92ffccfe4503139ff84f883854122a081304fa896fc57b20c55059283094185e0eef056783e9411720ca905c68330c71a20ab304f98302c1f160e4b079583bac1f3628b31c598b1044c420ee505978296414120e1306ac822241b260d6113e085d1a54ff04011db08ab8411360c9b054d83264166608b30559828841a660b8b07a58366c149609cb07958260416822ae696dfc330c3f7a13d492dfc27d4637d39bf877a830ba537f0ef507774c6fe122a082915ec8cafa5d7f09150414827d457b22bd3195fc519476ce12410ddc4b2fe66ce09969a5fcc03c187d24bf99b382ffa717f0f791a0c82b8a617f0ffd07a9482fe5e7e09f5111f4bcfe1c2a091504e983f4c1e2a0c95074a83654169e12c507de8e8fc75ee08a5051283494126e0bf718f3837da747f0f4d049b867e456e1223f870a8245464be0e5505aa8235419aa267d04998780418660e33090e837141b4e0ba707ad8336c117609bb06038249c120e0f2716af836b45ebe09371ce78388c148a0bf705918228c4bde2bef1237833b412863d51057186fd433f12f5f9f2f8223c14c60c2d052282fdc19463ff717b74b57e1c2a08b9079c833dc1dee2d9106818a6427cbf0df1152f8308c1ff2094d1b4b4a97e149a1cb0992fc385470be0dc504e282d3c733e09369c2fc24547d3e0b4f1ccf824dc1f7a250f1d7b828941a4a0bf706fb82c3c1dea29051a20867e2733f0915045283ef41e9a3af69f4fc2454102621af062a8255449de0a1306c98fd3c713e093704928be3a713f0e15148f83ce41dee3b8507ad8301c161e0ef51b6489e3c61a2344106fb8390c33f218dd05024a47e122a25ef15f78a07c33f20d33065982ccc1566089b07cd82b8c4ff23c0f06fb83f1417ed281f848a836b44f0a3d5106fb833b41f8a08a305fb4afbe13d60feb059982ecc1b6619f91950497be6b020c3d04f5837ac1fd60b33045982ecc1ae60f1b06d9867e4580a0b7104d1838c4505d24ef84098ddbc7fee334f0709824b45edf288304d64ddbe70de093710978d6044e5e091506d68204c4f0a309106fb833b41f8a0bf705918dde455c20e1305718366c1d3a0b33054c835cc190a0b709237c8a644b5d386f848a8204c124a0c2506fb82fdc16460e1306cd83e6c16660ab3044d82fac6b023b6092d7c36b4425e19f91ac08d2ba435f0dad1067824dc739e0e231b17884bc6b0238af114c867e4695f30911ea8833b2715f332f0599835cc11360ae3070683dc44e5f19f9058783bd46881332f8409834cc1b3619f9070989e1416460df7131782fda425f0beb0559827cc799d362f85e682c3a4c5f0e15048a822e41e720cf7077b82594102a3afd1ff386472505f09f11ac0830f41bd60beb07f5822cc15660bb3078d827cc1b6609a30504867e47ba139cf95a782acc13e63ccf1ac08338c1136099b059982ecc1a660cf318674f33e13d60feb059982ecc1ae60db31867c67e42a6920cf9fc78fd3e7fee334f15a782acc13e6318e95a7c2fac57ed334f86cd83e6c16660ab3044d82fac67ed394f87a1830346c9e0ab3047584e347ded364f84f8838541b5a09f304ad8cfa414120be507a9837f414ea0ced07868ef641bd53f8f871188e3a5f1f0df7058789e3e1dea30d10e7c84d445791238f90c78350c71a20ab304f983bac1f36318f94418b102431f3d0f044782534122a08131c478e34415660f9b070982c8c17ee082915074e23e122a0d6307a18ae4416660829044d8a83c17ee08a31eec862ec7ded3d0f84098348c47ee0e129287c3d341c9a093704478831c67753e0f86d68204c1e460d23095d4e83e17ee2a0f87d88251427ca0af09e07c36b4701e08129a07c3ffc4dee0b169c07c228c164622049807c25342e6e1dae9ffbc33ac1dd60b330559827ac57ef0a9b19fbcd60419c523f786cd83e6c16660ab3044d82fac7dee35811ff0487de1dea08169f7bc36b417d623191c6849bde66ce0e969d7bc385412c609f51f1b8bedc74ee30f706b38299c1d923366987bc385442ae0a01070a82eb418520d2905948215c181e090f05478363c1c9e0bed049b8fedc17320ec9044783ddc78ee0b0e9d3bc304c1ef60cfb18e982bea78ef0e1504e2830b41dea3b691ae48bfe433f230f89fdbc3fd4452d2fb7850082eb4516e32d107b38295c1b020f8105f682074434e0df106098a55c5fae3a97076d820ec1a760dc705138660415220a83077e837841f2609891b194a2de14022a3705d6482de1be20f7705cc89ce41ef60cfb057d83d6c1db609db063d834ec1f760c91054882bc413121ae09f1bc88dc62ae0a0105d68cb44546f0835061a8b74a446f0a0105d6839041ece0a5706c082fb41f1a093714ab8baf25faf23d70cc083b6c170e0c47075a83ed247af21d707ad83f6c1c7609bb054883bc413a20de090ebc304c1b0e0eb507da8311c148e0edb04ed8289c1d4e0c83054182f8c11a60c1304a38369c17ea099306e18314c10a60fe306538f5c419b627bd06a38b6f413a20d0c94abc885c5cad3157870a8855e66ce0ec917914b95e122a09f5041489e5c10ea0d3506f88321c150e098707ad8336c13b60da7049d836ec194e0abb174b49e5e1be20f8704238311c148e0f5b066d83b6c13b60da7065d834ec1f760ea7174bc7d946d2f0a911fb383bc2752f0e870623834d410e92297870a824dc1d920f8d07de83934562e0b9907bb82714762e19f914418a0ca762f22291c414ac5e18260f7b047d833ec15f60f5b066d83b6c13b60da706938289c1d4e0fe30fb28288c1f2609f505414885e4f4e1cb117f48229c134e0f5b05ed831ec10f637a69ff3c304c18f60a7b04bd83d6c19b60bdb05fd8201c10ce0ed90c038605273cf0915075c8eb9a63cf0e15078a832541b2a12c50cfc8ee2275cf1ad907cc4ab9e5ece0e149973c3d1c198e) (ReplayFast.packedGroup 6 0x3de9099d8100413e20ecd14199868451d2783109ea8e82c77662a29067582ccc1ce60af30555836ac16d60d9b052d831d4c0421cd923189408418420d2d1863518c6080209f104c08354411820d71048683734ab822fff05048338c17127060ba18c4cec8a215431899d859448062325cbc18c226c15360b33055982bcce8c1503184098348c36a140318a8483b34161e6751072f83854122a0d3f071f8347c1b6e0c17046b82b3c453270813cb0889f410522bd909ea96b44107a124107a38331c158e32e707ad83b6c17b60c2f04dd839ec1bb608b937a88a3e4187e431104a6875941f5d5ad1870a8245461e640111c898d2fc129a0c25049283bbc1f5e0cc31cff8e34412b229f3055982cbc1f160d4b04748339418b20bd904ba83762dea309f1070a836b4fc220812b3a8c3c641a7e0915072f836dc164a0c17046b838fcaf420af5068f836dc1402091505d6820a4351a155115ec831f415060c8327c08759c32ce45610b34833ec1eb60edb063d8361c1a766d8106488277415421920b928c328c1e6208e31348835c2f8a30ecd045f5714610260b510da88366c1f360b33055983b2c11965910b428c2d441ae20cf9048683c1439b20c79053582ecc15954f919a409c9845e020d73059982bcc1fe60a5b31c88238c1a466910b1c8c36b410260f4306a18358cf4c20e13072e94444145a0f52bcc8c736412195991870a83514178a0dc507628231412ee0bcf05b78207c122a0c7d364891c44a9220b5b046d8395416aa0f5b066d8301c120e080515fd83912d9230a1906d88aa4c37515491848a91c4416b608db056d83d6c19b60edb04dd8301c160e0907073d85cc44c220855060a8642475214711850085264128208fb06e8825a419b60a07060250c461c2a0cc307d2832a415c638bf153f8d6e411354511914c9c204f9c15911863c833e2d22308131a409c98436a1511184f8898843bd14111bbd082b8afc2323f7061683734139a0a09070982f941a46394f2b308ad3c11c60ab3044d83a6c1816095b0599826cc1ea60f0b04f58362c12ea0dfd1ac0833b42cf230dd075483fa41931401184f883854102623f7079683734139a0a09070982f941a462b4f05598302c1a36095b07a9810041c2a0dad07ff979841bfa394f04ba829d411c61679186e8226c19360e9b04c082ccc116609b30785827ac29a2081b06c583fa46b020ced040682ea419320d9d045c83df2f9c319f909de854d41ae60b3304f58366c6b0243810bde842f2d1c30e1506d683e94c8c20b3304f58366ceec20cecb7b0c24541c4a3000bbb0c3ea415f209cb04598326ca7815b6187a282b14f3814b61850082eb41a520b290794822a4129e0d8105f682074d8c15561848a83354fb0145618c3482eb2f2c30ceb077582ccc156609eb06cd82a6c7dee358121c057986102623f707098348cacc32b4f05598256c617d7a6186d683ffc19da14d5049e5c9861b360c5b059982ecc1ae60bf3187c5b186417e0f76a630c3b341cbd746187758cd02a8c30b3536c0591861ae60ecb044d835c411f20f0504715c18619560dab058d93504116a3605049682dd29f435f810f005de8687022318abd0ce62ca34167a1870a835141d8a08c506d79a80419dd73a18500838541d8a08c506d7833bc331a25ff07bd823ec1eb60cdb07038281cc9820a1906d883112a34328c73f505868610d63cb306355fa862ca27aa1074682e34122a33670f9c82c945d7d7aa1870a97f04e5420fd327a05ca869e8233fb10bd83b341b5a0c7d04fa8f8cc74163bb3129c8e52451d213d5067583bac16660ab3073982bcc1fe60aab06d582dac1b360a5b054d831d4b4426e2106db854d4c0421cd93e90910841f5d7d2184f883854122a0dad07ff83894e0420b2f17ff8e12c15c60dcd26a0824f4193a0a0904868279470d56e21848a82c9410522bd91807830fc21b24020ad10c3854122a0d4505e283b14118a1d6706db83ebc1dde1705041486a34219a7c00a210c2d445b7e0cc3048692f047a317021af0091902a0437001020058086185a4021a1a0827347c715fc1870a979041fa657410559827cc1dd609ad079f8de0413e14bc186d683974fb8153c184099700487830b230da85f7061b5a095d06ae8238c1a861488aae0c3d0c910165c184d6837343c7179c1850082454175a0c1319b3834a4165208a9050783a3c171e094f05fb837dc1eee0bb9043e82e641ef608fb07ad8336c1c0e0da705039d30413260a1511b85d306122a0b651b3059306128209690ffb5e306122a0a0f074782e3c129e0b4f049b899f41e9a0fbd07dc8ebda9e83336709d75dd061ffe6540aba0c36b41026098306c1831b41ada13d8a5a0c3ffc18520f8f19b38353a8683081305718338c1a8623d8a6a0c36b41cba0d5d07ba59506181e0a9f19b38217ab2830a0107ff83104597e0f16a8a0cbd4473ce0f7b0f12894cabc83336706ff5b90615aa0b0707ad83d1c5762262aa320d44041ef60cfb07ad83b6c16b60da705138b7e43ec17c4186349b002b8830a01048a82eb41ffe0d2905948283c171e084f04a782fb4111e0b4f133e83ddc1e4a3fb6afc0c3e9c25622df8a7c0c28041f0e0c47072383d6c1db60bdb05ad831ec1a760efb0c8e84b328703142d04095f606323a19e90b345b6061402191d0f009ba04e3020bb506e083f0415223a29042c5c606188e0e47076d82f6c144e0efb08745ba0614020941314082ed4188e0e47076d82f6c1a760efb0648832843751628185d69d2041a6a0d1d054386b144fb17481850082eb41f3a0a5d11f08c04419420c90a440c350c57217081aa008204aa1030a01070a82eb41a520b290794822a4141e094f06c082fb4103a088f04a69a4041eee0dc5105f85a2413e60bf3055982ecc17d62b4f1c688316c1c463c0f1d075a4061e320c7d105b5c4061f3a0d34a880c2eb410b20f9906b486f92bc030a0107a382b1c1eb60bdb07bd8376c1f322033042c5a80614020f99042c9f004143209690a005f00667a60bacae00c98141b59))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x89504ca977241d06089705eb8393c173e0ddf053f83dfc15fe0e77050482bcc1666089b0f4e9c7241bfd5dc9848a83ffce89259c9042782d3c126e08a53c605672664ba09f5133094722e39309331d6e5472614020df1048a83ee4f9920a4107308258412120d09054b8265c1cce397d1d70838ec1eb60f4715d88b6caf993091505d69ed2415ae0f5f073f825fc1f6e0933045283ef41e9a1f370da783d1c1eb60e3b064383e1c104e0a91043a82a0c2b427100bda4c37c4122a0c133aa483a94134a0e1f07cf83adc18be08a504999b902ea930a01048a82eb4fc920835061a82f7c107e09b70499822941f7a3dc6bf24d1924122a0837051b82e5c12660fbd196851926122a0bad06099f1241086097705ff824cc1f7a2d06be24c3b341b6e0cbf07de89032e893217b192e8280413e2091506d682eb4102644890614834a416520d6707b38215c14ae0a0f048783a3c171e094f049b82824e1020fb9057983bcc13e60bf307bb82ccc11660ab305d982c941b320c4b044d8396c17d60c5b07bd833eca4120f5b076d820f41b4e0d3b05138780413ea50810cc082a4415060c83067b8358412fa09fd066c82734153a286107098f83c1ea544898d5d82ab42ca233fb1b498b40c98c2091507dc84cec13e20a09057983bcc13e60df305f99c204166608b30559826cc1766089b05d582fac13560c5b07669482418ea083d04fa822fc1c7e0d1f046b82454159e0db7059284f3457b21a8d0aa88c03c19061967061f859a413fa0f5b0ec4831eca8c15209a088836b2c4131abb04f883ffcf8a27ff1044b8393c15fe5e410f4e8226c15360b33055982bcc1dd665c1077a83cfaffe333fb2bf88c9747d7a4f40bbf8c359c681d57f190bd950c4f6620af510fb8aa648a22398b1f5e8839c698e255b17e98f31c1dea091505d68204c1c7e08d70567831f4b0e20b3307a5821ac13d60d9b052d931c4b6e20c9b074d8266c277a08b304d982ecc1396096b0639833cc81e20faf07129c084ace24fa10eb3859a415da196707ad8cc04178e0c8304818294c36a140f1820082d441ae20c2107d0823043dca090d063c9c94439b15b71848a836b410260ae3047182574f4c20b1d064e82a74ace225a305a89c5c4185e32e728a082094878229beb8b8c3854d1c20fa5063c82de417960bb32818835acf3215671848a82eb41c4a1d6727d08659c2cd20d1d198083d6c19060c7b06d382774db014c71848a8330c5ffe0faf059783894e0415871850082454175a0d730765839ac113671b1066183ebc1c4a70210eb393e8432ce166937b09558466020f5b067d8320c18760c7b05e38369c1db66d81069d827741922090305508294c79d20d10b8d8c10041c2a091506d682b8c11c6095d3d3082c74193a0a9d2c588328c1a460c2d27c883bbcb8a2082508ec83ebcf882093138108e6fc4e360b2f041082ce450d558b1848a82eb4187e685107d7838943ace4fa10cb3859a41a3a0f5b065a831ec1b4e6d80bd98c5944e862) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa5705078243c151e0e8f06c782e3c109e0e4f04a782d3c258a139906cd82e6c166608b306b98202c2a12091525b08bcfc1e4a087d1d7b83d34126e62a92e2054aa69e82325cb154cf324115a2c2abe54cb60499520ecd051f532a61c2a0fff3a1483514152a225d070a82454175a0c13259483874123a084306218290c11260c93054b820dc497e0dc505e782ee4b3214b299463908a47d7a0ecd065f83854178a0dc507ab8bf4cbc520817060b834fc11ae0e5f309482bd4a3423292b094c3b34159e0c7d2d10578a61be20c130752826941b4a09e704ab8387c193e0eb70467831f4e7421ff533d0508a61c2a096319b39e304138a5b60ba14c27c41c2a091507ff9882411920cc9056483b24162a) (ReplayFast.packedGroup 2 0x1fea4069074682e34131a0f8d048a83ffcd8d20eff078b8375c109e0e9f056f821fc1afe09ff053b83afc114a5000b634dd1a4195a4f40ba34c2454141e0e8f05c78253c169e267d049b83ef4114a15091d7b501a61c2a0fff3e548274c1ba60fd3078a832541d2a0d9505ca96504968277f13ba094aa410ae)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 85, 93, 97, 136, 145, 201, 204, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 201 ||| 2 ^ 204 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h79, h85, h93, h97, h136, h145, h201, h204, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b46 b48 b68 b72 b100 b102 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x19340ffd03fe86ff02ff407fb0efe06fe817f433f813fa01fdc3df81dfa06fd0d7e057e80bf61cfc0cfd027e823f003f787df03df40efa1b7c0b7d01bec3af81afa057d0cbe04bee017c1e7d073e819f069f414fb013e0e3e831f408f810fbe007c1fbd07de81ef06ef4177b01de0ede836f40b78337a09bdc03783d7a0ebd035e0d5e82af602bc1cbd065e812f022f7824d004d43c6a0e3406350d1ac1468046a1c35061a005ee04341f3d041a800d07f541e7b07ea039e81f543678167bf019e0dea82f5407a83baa1d3d8375034f40a7a05d419d504eae01d41ed5076a81b506b5415ab016a0e6a8335409a811abc01a83eaa193d07aa03aa824f6013c1b5505aa878f038f701aa0eaa835540aa832aa09558055079541caa06541a55f052a012a871540c7818aa1a3d828f01154047a08540055c3f28387a0f95061e03ca86e560b940395021e8765020f7800f036540b2a19941fdd04cac03283d2a0e95034a0d4ae0a9402950e4a83f703254092b044a03ee802543e281e2bf81c506c5437ba0b140bdd01eec3bb8062a1d15068a06ee817770cee028a8645413b803ba1edd83b702454022a1e1406dde1adc0add016e838501854342b050a0e6e8085419b809bb823707054182a00dc0415040ac3eb81eba075d0dae000af87f903f940fca1be40be501f2c3bc81bca05e505ae0cf2e09e401e501ae87b903b940dcb0d72057280b9439c819cbc09c811ca00e50fb20eae83d9607641b6505b280d90759706b202b28659412c802ca1e6583990199434ca0d5c0a65f8099071940aba0c6404650432c00c83f4a0fa503d20dd282e9701d20ed2836940b48334a09a586570069412ba015c1ea5e0ea41e5d072e819701a9434bb0d52055280a9414b8394b80970329438ba04a40c5d022ec10b800ba1f9d07ce03cef86e702e74114a00a41f250792c0e48364a0b2501920e92e039c0d250292864902494024b0ece06ce878941c480b3bc3338133a062500ce0d128289602241c25061287a701097074e041281a743538153a002587f100a74393a0c9c0fc5fe049c07c50de282f100f143b8b06e2044e802740b88338a09c5c03883d8a0ec503620d6282b1602c41cc50662813102317803107c743e8a0f4407450da2c1688068a1d4506a202a2e1944094500a283c701c74363b058e018e874743c881c8be0d1c0645028e869102914048b0e220622811143238108b8247001143f0a0f8407850dc2c1708070a011d0f0e0ec2f070e06c2816143308130a061d8687006143d0a0a1c0e85c0d08350a0a8501420e42832160484021d0442870703077e0084041d040e87c103c140e0b0d82058280c143a081a0a0505c0038120a01050f020702818161a040a050102870107fb7830101014100a0fec000503f6c3ff01ff207f90dfc05fce03f81df906fc817e007e43df30df605f680fb43bd81bdbe0ef806f90d7c82be00be439f3067c027c823e401f03ef3817b067b413da0f781b7900f6c16f006f21d7902bc0f76f0cbc04bc805e41dd83cf20e79819e069e404f21c7806edc18f008f208790d76003c87ee607b81bb9057680bb073b7f0676027682ee43b7011da0db9816e003b4337209b801b90f5ce1f6c06b907b682ae00ae43973065c025c822e401703e73c1e700e721b39059c019c81db61b6c0b6d0e9c834e014e70c9c049c80db402703c720e39818e068e438720c380439f041c0fec81f6437b03ada0d6d815b065b417b203d81dd9c1bb00bb219d904ec00ec87b660ed8096d00b6879b01b67839b019b435b20ad81a6d016cc14d839b204d9046c006ce1f580f5903ac86d602d6406b30eac06ac8156432b012b3f00ac0f2c839640cb034b20a5980960716418b2045808590136e00581f9907cc81e606e64173301cc0e36831b43b301b33c0b3008da199904cc00cc87a66086c0e99003687eb01a6707d60d4c82a6405300f5a1bad872603264093208980099f05d60f8c83c640e3036320b1980c6074641a3203ac0519c3230123201190ed606d6878660e1806190d0c828600867816b066b4135a1c1801ad060cc0830103200190ff407f4e07e81be905f480fa077a41bd30f5602f4867a413d01d5bfe01e81ee9035683ba01ba435d305740174873a419d009d208e9c01d03ed20f6903b40db482da603681d6906b486ab015a7865a02ab412d201681e690734c0cd034d20a6901340e34e0c6804690434801a07ea4055b0dd40e56832b41750095be03a81da90456802b07cb41e5b03960d96836a40b50335209a9c165803521ea90754035486aa6032c0aa90154872a032a7812a022a401521f280f290394c3650165203290e940694e052819290e96824a034b402530f140714818a40a583453f0c960514808a4385018520829800a024b4025a1e2c1fc907e4e07c81bc905e480f2077241b9302e40ce48272403901c5bc3d901d9206c90d64056480b261cc80cc90316868b0132705160464803243e901e92074986d202d2406921d48022df06a40e16830b40858105a002d815207f341f9a07cc1bcdc17981c9206490d240524809261c4803cd03c4877306e27837301734339a09cc01cd01c4c3b101b1205890cc404c4e01881ecd0f4483a201a2435130766054480a2439100d9bf832206b34159a048808890166c3998199a04cd00440f84823370066078487d341e980e9a1b4d82d300d343a9a0d4c054de194c1d090684825301424121300840f04838240c10029b86820282404121e4c0e4d0326c349838120a4d01260e26f831301134109a004c1f8d07c6c0f18101200090ff80dc6e0ff00b8d03f886fc02fc4071b01f80ef8837c43b180be3c33e013e201f106c602c687bc6198c098d00c683bc01bc70d78057880bc439e019e204f1823c003c43d1a0e8c1f71f83dc01a340ee21b701a8d05b8c06e03ae20a8d06b802b8865c704b800b8879c41ce00ce2028d869c029c4391a0c8c0271e1c700c7102468223011c410e300460f86801c43f601f6381ec06ec4176203b01db106d8c0b601e1a19b104d800d8f87ac03ac40d62070c1ab10558c361805621cb106580258e08b000b1058687cc00c343a1b0798039886cc416600663c3a601a6205310c980498804c61e300e310318868c028c701180e18830c408601a1a083181430243400621fd00fd1fe07d01bd105e880f4004343ba306e802e88674413a03c1a01d1c3da01da206d10d68070682b46060c02d10e68833401347823400344341a1f500f510506c0ea036a20b5101a80ea8e0d5005510ca8825400834381b00a80f28839440ca034a3e0c0c0a51012887140314408a30428002887e441f200f23810306e44172203901d910406c1b200b22000d0cc80ffaf07fa04c881fd403203d220e9181a406a4415221bf40bf5c052007ea1c91064802488224600901df50f8883c401c47e1b100b1101888744037d40beb0cfa068881444322013ea0911c02203c220e11030800fa868460a1002110e088304010478204000443dea1fe00ef5037ac1fc00fc21be105f001f0e1de00de10d7a82bd00bd40bc30cf004f0807843dc01dc3e06e01cf50d7082b800b8439c3067a06708138411c001c387d803d840ec21b600b6101b0c3ac01ac20561027a0cb0f04b000b0879841cc00cc208f582980098438c20c6000f5c3ee808c2086107ba03ba86dd60b740fa103d086e802e87f01d001ba875d41ae80aea1da18368065d412ea05a019a104d0e01741e7500d0839d07a841d4303500d5082a840ce834ebc054039420ca102500450829d600a01f210790809d01c870d90059080c843a401a420521871d031d408ea09200875f00900f10838840c4034420a21808807084184204200075c104000421fc107e003e086f060bc01fb501e0877003707817006704138201c00fb50f60c1d800d8207b50d600560e1bb402c10e60833001304176b0460006087d041e800e83f0da005a080ed406803a820d4181500650412821db40db50720e064005b50d20829000904388306200220866d41368036bc3d6810820eb500200fc081ad60f8007810d5a86e002e0701c00ec082ad41b000b0219818260006043d020e8002b5f03400d40872d4150005021c81832d012d4090208b40881c01003e0200b50780038086c061f340f35058080c007407834001404120207341b35059ac02003c020e01019a0300e1d340d350d00828000804380306000200814d410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b15f849ba611d616eb059587aac2ef60b7b15f84b3a62c6215f89a74c5694145a0c391554824642cfa1ea910d44bda6145a0cd5056a8255477e12b698ab8859c43ce209311f384b5a612260a8a9ab4c30042ae20b3b0f9d822ec16560cab0f55823ac2bd616ab0b38879c42ea208d11634c2824126215409234c558c1449386985168786c2b7635a89034c3004167608bb059587aac11d61e1b0b55879c412322da985e0855026b531e7d12d4c59f473532aa9048c82fb44353169d0eb64faa6180208eb0f0d859c415422aa98ad2830e43c3122a98f268573279530c63049e4b2a616560cab047585b6c2bd60cd5187885a842ce12f29866a82b542cfa1e7d1594c2a743bda1d6c9194c30042b760bbb0595832ac3a561eeb0e758276c67913e29860082cec3e7608bb0595832ac3d5608eb0b6d857ac2d5633c89214c30042ef608fb0a7d82cac19561eab047585b6c11561deb19e4c2b542a8230f119644b7263c9a38c9191087f3273930c010f3d875ec16f60b2b055587aac3a5615db0b758c082659317c10f3848b2618021ceb04ed8d3262ce216a1066a4e3263c9a0b349464c7bc46193174d0e914832612e209a50b24879243de1274985118582c2b960b3511a4c75343a453d498e98828225a9331490fea4d5262b4a0a3912784e526105a17d518a4cb6c41315214984898572a7c9308930f654b9262aea082d0f858744c13152a498ad285ef452821ea50f0a4b1263a261f0a9a24c28e42b4924498600855c43ea20b511b7848126145a38090b114be26180215710bbd823ec29f60b2b065587aac11d608ab0ef58cc2273130c010ab8879ec16f60b2b0f55874ac3dd616eb19844aa26145a0c2304118290c3c8635090eb64922618021571059d87cec11760b2b065587aac11d615eb0b558cc262ce21e710aa0874c46ee1350985168588c2fda0c030fd185dec165608eb0b6d859c4101a08d49504c2cac2ef532098b98879542ce23ac1066a4d0263d56173119604e0261846082305218790c7fe31fa30601875b26fe315a5051c8e7c277e315950eb64afc6145a162306118208c14061e0312f8cfec43f4539f18ad2893c42c262ef090f8c2cac3dd630f09778c54342cdd36f18504855042bd62af18655822aa65e3177b16b882cac3a6234f18475859c249e315a50fa4826d4436130f18ab8856942a920b4905044ddc63aa20a0893b8cb9c42c453b7186118208c14062371852187e8a7ae31e430eb64b5c62ae2177b0a7d82cac3d5608eb0ef58bec27ce3175105044b9c610463a711338c2b8c3f453a7185168308c10460c03064e875b258e30c231c388798c3f45387185168308c104615ed1fd8c310c3ad92fb1850485d443ce127b1851182a2c2b9615f511d8c25343a453db1848987a2a5b631d130ff94d6c67c0225b18bbd8fe84482231b18595823aa43632cb1059d87cec16560cab0add879f42cfa0c3d0f9e8b48259630c011fa88fe8442c23a810f3e859f4187a1f3d14a0874bc29ee1eb51c18831ac14d6166b059587cac19561d2b0f4d8766c39d6154116688ff442ce21fb10506876443aea17d5044585c4c10153831858885c442bc20b611f104ff462ae215a505168588c18d60a6b0f3582cac3e560aab0f758316c1576095b0504854c42f1215390f0a8558c144a173d04d487d442bda0a789668c5824582209710ba98582c3de217e10f9a4fd46180209710ab88cf843cfa167d061e87cf45a420cab04d5873ac2a36099b0fcd87f6c482229410a7b874bc3d6a31910f9082cc42e62093105888563c2e5e0c6b1cf08793416561fdf059a87bac2fbe1e0b050482f7c3a2616090aef87d4c18be29918bf087bc2632315a5051687ec464220b110635879ac16560aab0f7582fac14b61ebb04ad8f4446e2216a50ede82a742d3a09a09b88c56942c461e1506248558c2dc61fa29e88c55c42b4a0a2d0b11828243e120b510f0a824e43dc61dbd0f52832742d3a0a049908c57843e6a160b1608c244c2fe617d49208c30042ae2177b0a7d82cac3d560c6b0ef582c442e221f2115504cf8618021fbb1a5087aac3e42096b05884e78618020ccd0f9085cc412620aa10b5082c442e5e0bb50f0c8557c18d61e4d0baf874dc165617a905ed874ec2cbe09d50fa6828fc3abe14df0a9f873fc2e7e1f7f045f855fc2d7e167f043f876fa42c30c010ab8856ec17761fbb0595832ac3d561d2b0f75873ac12d639a09230c55c410d6166b058882e242c213fa18600855c42ef608fb0a7d82cac19561eab0635823ac11561deb1cd0c2c442e22154104e082b843f6236a185c4828224d43157105988aa8610221fb10b848282279431e7d14a0859f2694315710add82eec3f760b2b065587aac3dd61ceb04b587ec4162217110b848f48610220a089690c59ac162217110af082d843a5e1eb51f10c20d43e6a22210bf94988615c21fb11510c54c4141132218f45888861226160a9e10c30045f820cab0455873ac13b630218aa0879c42f820ad497e0c300410d6166b0f2d82c442e2221c10aa0874ac2e560b2b0f9585b6c19b638c090e0c300413821dc10f3882b5475830aeb05558576a658316eb0b3848b062ae20b31040887ec449830b5105044e3062b4a16231da087af43f4616110ab1832943c293b418516875b43bda0ad50faa82a342aa9354184d2878942f521d5894a0c28b42c4609bd0ade875b42a7a1fa29320c2694158a1fc90acc4c90618023d810655822ac3e7627810fdd87aac12d62041858885c44182216e10aa049e06145a1e7d0b3e874f4470309bd0eb64f6062ae2166b0af582c442e220a1118c0c7b841411218184d287b645a012e8185168757418ba1d6c9d40c28b42c461e7d0b3e874f4167a1d6d0f5e87e8a710315710ad2859ac2bd61e5b05dd82c442e221e7d0f708766414121f890f0a4b406134a1e250bd48596272030c010516822a4195238009f00c56942c460813050987e8a74030c010516824643c3208a90654875a416d238018eb68a0062a8208bb1000c7aac2d55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaeb194a4db56123226d58eed87aac16352ad58ffc8cb567eaa08ea916ac7ffc39ce0add048b4d35619061d22926ac2cac3a561540946ac2bac2ce130d585958786a41ab1e1b1faac2cac17352f5584d28288c124a08310472856243d8a30c89eaac20043e8217410b5c495565e2a0b9d04d64a556134a1e3d0ae2826627cab166f058682f9a6cab150d0b8f499562c460c2304118580c46e122558ad287e14537239949a2ac5d4c19a609130449822cc3e662b149fcac30b4144609dd0eee85f5416dd2b958b6d8576c16560aab0e9587bac15d6399598788ca52532b1d2b045582cac195608eb0af58c3c42ce13a959e8a8588a552b15bd0fd14ca56180215710b38879c43a6217310504875442a8130958f3d887c460713f15858c87d625e2b331506164dc562b961d22938ac7434182d3b158e8682f9a562b1d19054c4cc561032091d0ef44f45615c616e306064d45617962e98928ac59443a1139158ea187e8a522b0b2b059d4c45654123e00908acb7642b153e158ab8856943b1217890f0a4e8565d32082c950ac26cc642b0913045948856195608fa9e0ac79ec3af60b2b0555874ac16762de4980ac25c4134a0a23058985c4c11a60bcb0f788748c2d8a152517724b7963a363d589af2c25c42ea61dd3190287bc263cb173d05f6824627dcb1f2b048d4bb96134a1e1305898244c2e2614f305e58f69279cb1f6904a18201269cb0bed0ed44939647320bba9c72c300419b208a1046c483962c661e3304898744c2f66167315b2c78e41971336584728244c29e53d6584898784a5acb1ec504724d5962c861fa292b2c5c4c126539658b318262c3a260c2a90b2c56f43d7a0ae89732c748c42921e8a9332c26943d720a730b398244c3a2615cb0e798f69248cb09a50bd487894134a0ac50fe4877a46f4b163304998244c2e2615cb05798f6965d3208e496d2c7ffc3b3e1d4704178327c777236a512928dc9461e136a58600856942c4616150ff18304c3f46177b047d853ec16560cab0f55823ac11561deb18ec4dc962bd61deb065587aac3e762d389192c2cec40d20b2b1f544d49619561cea9292cd5a47db139258fff85b7429ba1eb69092c3004145a08eb057582cac15561d2b0e8d8aaa412322c258bb487da4533124258f54875b2704b16450fc285a3a604b3e010f3e480962b4a16450622876da6f8b09190b54875b2778b0aab0e8d8ac62678b080104b882694185a0a230f0985d4c3ba60a3304d98582c17161f4b0ae5824ac4b0a098b0ec58744c15261ed3065987fcc185616f31d2287bc4138a1d0913228748c3a9a0b25055e8738c11ca0cb50eac82c742e42157904d6879a43d02163d1d82499163c7a21989d22c2004134a0c2d051182d343a4a320515c28748c2b8a1e3d0acc828d43d8209ed0f4082c844ff12b85861682af439c60cb50eac827d44209258584168e61612e20a230be682d343a9a1ef10e91898e43c7a208504498302c146a1675053a874242cc615d30549878aa410b09d30b158ff643a1137058e828789411c93b058400820a42b3216b30f598224c152609d30505874242d820a349082c73e43e3a1f829702c786c2d562b189302c2694169a1d251bdc4c816169a15889102c74cc136622b89602c20843d0134058400856843b421e809402c26942f521e25057c4ffe6173a363897fcc7cac29d537f986558796a4ff30c2d12fc8ba642f9a1e8b04898582c171636f892fcc30b43b960bcb0e8985c4c3c161f8b1b7cc8764196926f99e9c88be42c1a32f98a8685fba45f3160d0ad38d3e259f3160d05674d3e62b4a160d05c387434102e09b50fa4889e476f233e111944ede6180215711d40859f44ee2097b0abd82dec73921f2b065587aac13021dab0b3585bac2e221e710b848278244f308fb1fd0832ac45913479974c82f4c3a261dca943cc30043ce216710ea882cc42a8137b9975c856224f7309b50a884eee618021e7b05bd82cac3d561d2b0f7585bac61e231d894dcc30042ae21e9104c8829c25d730bd30be98744c11260b3305d988ae62a3216589e5cc569c121a1ec69a5cc7bac3bd60b2b0f55879ec29f620489f9cc28b415aa0cd50f2a8595446521d6d0ef6879f27a73160d0b674b4e629f62bf09a9cc28b415aa0cd50aca8d56262730b2b0b988d3c27c730aab0ebd4b8e6758216709b1cc76741359263984b882694144609c50ae28cfa2787309c504724b0e612e209a50511825142a8a08e4981cc2dec681239889fecc79d42cc52fd98e8685434162d27d98b6d8576c16560aab0bbd875ec40912dd98b898554a6bb30c2d0511857743bba08b498eccada44fd121d9865e826b27db32c1913748ab64180126d98e84859443d012ad992f489fa265b32a8919048e62279b30971051187a242e9a0bb10e918c36642921e52906cc28b472b23c5897acc5dec17763a8093acc7ffc2c9616cb0fce82b0a46b31fed0eb64f56655522d59904c824626ab316550eb64956615da093c9cacc276c3bb60cab0f5582eec163635a89b2ccf664177526598ee28598a74b30801061685c542b6922598f26825ba78b3170d056a830042e1a27989c2cc7bc415a61d4d054987f2c3a452f999ef487bc26f330ad513cccbda43b2a154095ccc244c3ca533998be887a0247330cab04ed4f6661956151a96ccc5bf42cc53599840e875b24b3315c104508550253331d6d0f548550243330a3504ba8598a5d3309a505118778c17c61d22954cc55c43c361d1b059582aac3dd60aeb1878828243a621670904cc3004145a0ca9045489c663ada08e90aa04ac6618022aa9048c85da4155215409a8cc30b414460b2d0b968748a62330add0b8b484663f920cb89f0cc7a243de12e198aae821743ad9261990008550274330a230ae58748c2dfa2e489e0cc22ac2a812c198e95822ac16560cab0f3d823ec57e120198f9d8d5a45fd30cab0af58c3c24fd31e7104688550257d30b2b0f754cfa63de21d231ef4c2b4c15261fca9af4c5824141125e99374859c456d209310f758b5c41656) (ReplayFast.packedGroup 6 0x308396be828b241070b531dba4fc0e144615cb04958738c3a453b0384d287cdc150a08169181c744c3da53d0384008940c185935038fff8c1d24a071d150b8a8753c115e27b09081c25346a313e039f9a8e0f43b6d3603866582b2c12261d1304858214c3e162f7d0aa882dd248070c0104e0857042cf130039f728766a40071d910bd84fff62b363f5505024dff63ca61d5304898224c17161533185a4f7f611f60cab1164890a24bfb22c911944e7f62e2616cb0ae14c7f67c92153290fec7eec3d56096a977ece2044f1a26fd865587cec75012afd95048226a65fb30fd043c48bf671fa177a9e7ec54c418092cfd9b2c8286269fb3dd5048c493f6167638fd85958786c123130fd8ecd87cac1236091897bec30b414460b7d0ada4edf62c3a1ec295bec30b41446157d0ebe87b0a5afb1d6d059d87cec16560cab0add823ec7c020a7c973ec56943d360b9b0b0287814130a0938913ec30b42b5e0c6f04d64d1f6441a1e12923ec5c6c15360b19066c4c1f62ae215a50ea485d24141137bd85c887bc24f7b15a50635879ac16560aab0bbd8256c627935bd8f6c82764176d39bd84b8826943fd209330a9985c4c11260af30ea982394121217b0915ec754c76e93cbd85c88b2f617a21e809a5ec244c497b1e530bd84e2f62e360a9b1f8a4c2f66e7a20bd84d2827643f922f149b9ec58cc2a66091304498784c467b17530ea98d0f25a7b09a50b6285d843a11393d84008af741349313d9f0087852427b0a9b0595831aa5c7b091305c54d8f63c7208b8931ec332c1396091305498784c2ea60b531a1ec5ec4796a0bb09c1ec26943d0a16850e73480f6100209a50f2987f4c2c6617b115eec7fa42fd20ac1126e4f776100209a50ae582f2c3f9609130b8982a4c3ca61fd30b1982c4c15a617b105d887fa42fd20ac11e5a8937613b217289c6ec92342d9528dd8511820b43d16158b048985c4c2b9616cb15aec270c2b86235d8f818f5762dfa1d2296aec5c44162226a10aa087d444c41315d85168288c3ffe299d0ecf8751c12ce0c9f0b278223c4f3a1d6d046e85aa412321e1b0e8d82cac15561d2b0575896724f3b0a230fff82cec11760b2b0f55823ac2d56259d93f68ff342bdd299d856e8588c39be21ed1d4e8aa74134631ec9d4ec26d461d92a9d8b118f2743b4631ec9e4ec55c4145a0a230b118c7b4109a0c4d055182c3c109e08df04da89134424a0b5f0eb682efc2d520c7f048c879fc3c360b7f0595874ac14f627ed05a185bbc15060ac30b6f85bf42ffe1d230eff825342bfe14df04ff82bfc11fd2fed8b388a1e4544127ed84008300439ea1f311d2c87ec43b221f510eba855043d2a2c0498f6c26d472d921ed8600855c4145a1e9104c88599c16ce16270fd8823ac15d60b2b055582cec3a3637c49876c30042ae20a2d0ab08251c118e09070b88831ac2cd60b2b065582cec2a3637c49cb6c588c475a2e6d0f518cf3460592e6d8ab8828b42c463bad0ba2823142f9e0a0f19e6875b42d9e16a90541824641586091b0e7e87cac3b3608789dd6c9e34409a33cd135648eb618020b3b045d82cac3d560c6b0f0d85aac435b17110588878644b3209189356c28b43ada2e2d10928a2b43c3209190bb482fb47f4230249456c786c2a360b1b0595832ac3d5617ab0f758236c2ef6166b0f2d8776c7c0217110588859f43cfa26a114a08e3025c5b0a231fe685e3a4c5b0a2d1192889e43ada3e010f3e82fb43bda0919136a82b52505b1eab0eed4c0b614460bef1fe6c2a0c158616fd0e9182534579b08bd0e714cf362c460a8d11928fb342b460a8f04a78f7543e622995158c4fb36759a098f0f98884942ce13acd9c1a889e47c023f389166c28b414461fff04fd87b1c142e1de70f0b8245c3a2e1ee7116a8739c13ce09b51226875b42d5209190f0d8546c16560cab0f5d85dec17763e010b3e879f4187a29410ede8758c4ee93c4d85418793410aa15f49226c2cec11760b2b0f558b812409b0a2d0b1185f743fba0c7c93c6ccf8442c13b8d8600826d415ba32090b88887042a81358d8e95822ac2d560b2b065587aac2b7608fb045d8ea024d1b0a230fff8aa3616c616bc9946c25c4144617530ae58a322691b30d50e95492362e26388d8ac5820b2511b09c31846c784c12260cca9f86c569416761f3b0595832ac2cb615eb1186cc3c43c293d0d85168588c2bda1e630e814e436134a168f0b0787b9c4c1a17e304a48d3d24c1b09a50b4787a143dcd320d85c58883612261e8b04164b03654ea0b9a9a06c86d41349240d8fff858cc14961de90ff4858a42f392ff58ad285914184527f58ad28588c2c8a2c7099fac28b42ef608fb0595832ac2b761f3b11c0859f263eb22151f00487d610ca1e650bb28dbd65d322ee50ae587f2c12260a930f298b3d615a63b749a7ac20b449eb1e8b187a8562a51eb1d0d0e734c3d6122617130f0985d4c2aa63b7493bacb6643a453b758400825c42f620bb10fc883144716935758efe85ca24aeb0b3b0f9d82cac19561e7b047d899525ceb15ed0eb64d9d612e21753145a8d79254eb0b2b0f3d4c9d63d021ef11e3ac778413a235e49a3ac26944e6a1ce70442858da60eb163305258bc542f3a08189bdac26b42f3a3bb585c58244c149533b584d285b142f2208e50ad8822e416f21e3894dac254c3a26167290dac2b142d313eb58b148ead43bd21d790f1c4ead6185a1629065c87db410313cb58400825c410a217911c5ac7a04516b09d10f784c2d6185a2555040c4fcd65a6a09a4979ac2cec2ef62940939ac26943e0a0a850f734ccd610020c2d05648b8d25a6b1685054282c5a4a6b17130b654e4d6134a1efd0f628598a426b1d8b054985bca5c6b08010616833243bd21716951ac5a6c3e561f7a911ac7aac29f53c358ad2829c43fca0870921ac2c6411b138358ad283114572930358ab987be2406b1fff0f0f82b74196d37d5859e87e8a4fab3dd51d004ef563ce216710ba88f52247ab0b690eb64f7562b4a1e1b0e8d8aa6416560aab05a4874ac3dd6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b04ed8816a5cb7080104b885694687a0bb10bd885a3c130a154f05e8857446f7a1e80942dc32743b79305b8ee882ec240b7379906004fe6e2a9a0bf497cdc3004145a0aa90b5489c6257370cab0af58c1f247371ded056a4f66e16561eeb183e4d66e2f521e5892cdcafa41411399b861685ea448ca1de90b1c853b42df2269b8b0e826b27537080104b8829843cc209989e4dc30b415fa27829a4dc200412e20ccb04e58244c15261e130ba982d4c3de217b105d88cc6e17223398918dc2064185208010616820643fd20829043487ea45ed53e1b8589824cc3f16081906148edaa543716230bbd8b06c4bd61fa2960dc55c4145a16230f758286c2e360a9b0bbd873ec14120b190fd1856f471ca0cd90e7482124133a09e292f5c56f45b460b2b0add859f45d02173b0f9d87cac1956169b0f8d82c646ed53ceb84708a55259d708010616820643fd208290614829a418d22f6b9761826b26ed715bd046c49dae6f4a09a49db5c30b4778609ac99b5c288c4be63fc311f98d74c1002097106168acac150217711b9588eac675609130fb982e2c2b96092b04d68b98c3fd2171d05348747410d209c30b6585c4c15e6380b15d5c753439c533ab9b99830b247570c2d051188aac12261633066587fa4138615c30b8e87d8c2dfa26ab84d68748c3f1632ab8b8982f2a45570c2d051187dcc171609ad173187fa414d208690f928538c1799372b861687a2c7686158a9595c2004185a0a231c45854542e2a0c870a8085c043e5a3c8b0b7e877f4669639cb181582f343d16158b048985c4c2b9616cb0e9187d8c1385302b85118538c3a4615cb0ee58244c3a26163306658232c3fd209c30a7c87934108539cb84d28288c51960bcd19658270c2ec61d23131c8cd942b9532cb84d28332c2d9609130b898ca3415e63c389465c25c4134a1e8b0ec58244c152617530b798f0e43de1334b84b88269414461d7117458962c12260a3304d98572c651a1d2305e68262c2b161d8b0e8985c4c152608530f858554c126616cb0b79875d410321fe904e1823942aa20b63064182264176209690544855624b171f930b8587a2c3aea0bcd1e6c855425d17097104d28288c131217251945cb9941799228b97fc8766a791715c305658744c3e1615749c45c25c4185a3aa31731882f410321fe91931820a42e3a0a690434859a416e21f7104e18332c2d9609cb048985c4c15260a530fb98572c15e6158b05a989fcc70160bcd04a68bfca701709a505118748c3e4a15c504724bfce3c620bb11b0149fce144616fd0e9187534179923f3861685ab43d5a172d1d51497ce7ba621f305a38559c45a521f38400825c441e608910b488780471660acb0f658744c112608330f85854cc103224b305ba483ce100209711859822042c020b710fb88e2cc19960acb0b6587b2c139609130e8985c4c11260a930fb98242c171615cb0429820cc3e160af30ac5854cc16a608190ff4892cc185a0bcd1ad9826b42c5209ed047a855d42aa215b50b7a82ec26b6709a506168288c2c5a0a69043485ca4456614e304a68239474b21f3905ba48ace134a0a230e9187c945ac924b384fe8d5d2716715c304fe88e4a61670c2d152988ccc122637338b198332c3fd209c30b8e8ad8a46670a230f098242c2b9631330ae18cf4c7ab93133840082b2c2d961ecb0e8985c4c11261f0b0ac5854cc179a08190ff48c0cc3d0216691c094c0ce10020a23056087b043aea08f50ada85bf4476133d384e187c0c56c53dd385118575c6ba733350b19824cc2a6609130b898224c2b96158b0f658270c2b8616fd159148b4e10020c2d15298e24c2e5a2e63040c87fa42e3a166904e18332c159616cb04898744c2e261e1304858572c3e16158b0f4082b043d820bcd0eba823d42b6a16fd10814a94e10020c2d0a8a85c543f5e15010a9688e4c15961ecb0e898224c10661f0b0a99820642e521dfd0aba48e4e144609c30ae185bf43bfa2a930b94820642c660933048985c4c2b96158b15914aa4e14461fd304198244c3a2615cb04c58ac8a7127080104b882694185a0a231c09855f416fa092d15be8f08c19960acb0b658206412261d130b8985d4c10661f0b05798562c179a0b750aba85b042e521e510f9c87bc4131208e49c09cdd8c56c61ecb0449854cc10321fe90400830b414461fff066582b2c12261d130f09877cc2c16090b054582e2c3a961f0b0b6a826b413fa09ed0f14855d43d0215b50a9087ea42e421d210f2682ad4551a1ff49bb1cad8c4ec71eb51c6e4ed8e3c12155095b1c30b4144609c30ae1827f42dfa09ad05c587e2c122617130f458ec8a5cc715331a318224c2dfa1ecb0ae14c98e185a1fe91de185c74511934638511858cc2a66091304498572c3d961d230f818270a4f471f2b0edd829f2574715710f758a8845cf93da393de85c425b47171b054d890d24b471f510aa04e68e3c9a0bcc94d1c74ac2d560b2b0f55856ec11762e810f3e4ea8e185a0a231e118206410522323048987a2c19962b7d04e18570c135a16fd0fc585c4c76470bcb1591c748c2ec60bcc9191c30b414460b8b04d6855f416fa2b7d056585b2c3a2617130f7987c2c2b16157504ca8888e3d6a082c9e11c30b42c66153304898224c17161ecb15be826b27f8709fd06148570c63fa08189de1cd30c10012bc38400830b43ca61633101e8b10c176217b1040c826b43a420ac11761c312c3d020a9306494eb0e2c66153304898224c3c261753115e4d30e10321fe90414859a43d0130c386168573c185e2c390a7982bcc768709130b8982e2c126616cb04d68e10c3fd1254384b88288c171a0bcd04fe8f90e73fa158a9721c27f42b86264386658272c12260a930f0985d4c41052c4386168332c407a38438b8e8270a5087097106168288c171a1fef048f89e0e179a09ad171e87a2a67070c2d15418244c3ca60ccb15be826b43f160c4b0b8982a4c4d052e83861687ffc6f69268384698324c76e92a8386168784c2ea60b8b1dba826b416a62b7d1441c2a4c1395) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164505e14b73e12e2175305458873c3de129cf8bc88c73e7f4e17b090e7c77447f353ecf96248254a5d9f1f9105ba4db3e184623a704114eb3e128e166713c688132459f0c230a7a825ec3e56083a9267c7f24681938cf84d2878946b3530cf8fc58c8342e26351497a7c25c414460b8d0ee64ed3e12e20a230f22825142a8a1d450f838549c164e0b970ea787b3c2b9e1dcf0617828bc709d3a4f84c68cbec69f5324f84c68e91a449f0bb10bd88748415821e809227cd124748d384f84d285694119e0a3912478578c2c2608150b0a8f804125e16850472853cc15e609130b8982e2c126616cb185a88a3c791e0a0d05868579c136a3dfc9147cffe418593c8f86168c30c3dda15c29247c5694136a2ff704828d03c561e092f0b22874342bcd3b0f9b1d830b2561f09a50ad2830b42fc60b0d04728579c29e61cf3057987e143b0a09130e8985c4c181e1e8f0f0982e2c2ce6093310074d03e134a24bb049785f8c3d6a31f69007cead46c7221da97fbc269479ee0a0d177b824bc131a0c8d0af382b3c150a2e371cfbc7a2c4eee158a98fbc269411ca213504164bbde134a17e30b42823942de60a930ec58888a79ef09a51d23824bc2fc61685047285bcc15261d8b0f5a8543410592777848985c4c3c2615531cdb48dde185a0c29040c85db42d3125778401823d272ef28770feb85e7c5dca2e990ae587f2c12260a930f2987a2c15a63b75058b82a342fde3877971b873ba50ef0c2d064682634656e1ead0a8b877bc49ea3eb695dbc25c43c260b13048985c4c3ca608d3139b4e6de100217b105d88314467313eb7971b823ba5d6f15bb05dd82cac19560b3b129b4cade12e22ee5174c8572c3f96091305498794c3d160ad3119b8239c12ae27378bd882ec43ba233378fc887bc2466f3b751f1b8205a5a6f24030aa04d4de16120ad0929bc546c726f2aa917cd82462626f0c011612828b27c6f1fe7171bc7ad43c9a1dcc931bcc90460fa1eeb0af5877ac16560cab0f55856ec3e7614fb1d404c0de185a1f6d15dd4ff5e100209710ad28bd9c3fca3ed7186b8224411e208670ab385d9c5d3216450ae58d2f42d8d3ed784b88569439e20a4705a38331c5d32164504228572c3df61e07048982944497930d784b885694144623570ea282e5c2b9e0c2f165d824ba46af15a512ab87f5c148a286692abc569448ae0bcf0b17854bc5dca2e990b2282e14108a15cb0ef38263c141e09130f298e8ea48af15a506168ff9c5b2e1e2d059687a7c2c2e0b85052282114189e0ab7194b85c3a5b2f15a506168c85c170a0a4504228be9c492e092d0b968545c136e0c8f194bc29446e7a17b1164bcf76c692f3d650f294925e4ed62ee5174c8572c3b9617cb0fe58244c3a26089305498794c116615b30f9982b4c4eb63b750f638739c3dce21db14dd8546415ce28e7192085b9a642f179f058b8bb945d3215cb0fe58244c15261e5305698b96a7fcf15a50b22880943f0a1d85056387d9c2f3e1e9f0b478553c4ed62ee5174c8876c2b961dcb0be58244c3a2608930459856cc3e6629bb0a8c85ddc51ce32410ffb4a39e185a17a91acd8287448192f679d5382b1c125e0cc70a9787d9c2ece1fd70bcf87a7c5dca2e990ae587f2c12260a930f2987a2c15a63b75058b8cbec39de1eb50ee6879342fde386795ca8fce250cf08d70aeb89dac66693fa794da82ae25f4f080f0f278279c14a22e99186c85ec2474f302705164f69e145a1d2b0b558a68c16561eab0add879ec1176167d06118ff1c10453aa78ab8828b42c463a470f2285d143e8a08c50b838221c3a4e17270bcb82f3c2c5e08a30b518ba645dca15cb0ee582f2c3f9609130e8985c4c15261e530eb987ecc15a63b750ef38bf1c470e222785168308c104636fb04ed832ac177630278b3e879f47f8f0c9d173a4bf1e18020a2d059d85cec11760b2b0f9587aac3c36159b0b6d821ec3cf6179b0b3d85aac15aa0cd506118208c2fda1e9d0b8182c0c3a72163910a3854dc668e098f13a3855043d4216a10ffc49d1e18021fc115a3c7d443f71334784008300412f216f90ba1831a43caa1e810ea085502428f0c0115548246415521ea10aa04e91e2c463787059d87cec16560cab0add879ec11f628478b3e879f41846082317c3c798c4ce1378785168e5ec1656177b10c388e1e2af61d7b065582aac177615db17944a61e15aa2b29066a4861e1846082313b88dbec49ca167c9d43c56943ffe159f0aa38751c3cce09670f6b87f3c105e089f05cf8ba644ed62ee50ae58772c17961fcb04898744c2e260a930f29829cc3ae61f8b05698edd4122e164504c68cbec72f634fb05958223c3dd6177b18788cb642bde2afb06118208c39fa227b0b818593c48f61eb71b7d8576c3bb60aab0f5582bac16361e71048c876442f9226649b7dc28b415aa267b066a4abee5ef60c00997dc300416761f3b16548f8a269f70c011cbd82cac3dd6177b18788f5ec5ef71d7b05bd8e72415561eab0aed85bac69913d7b85168588c18462a7b04114e5ee145a16db0f3d82b5419aa0c230411899ee2fda1e9d0eb64a9ee1206160312f8489ee145a16230b218250c7fe1247b8400830b443b62bbb04d68d40c14d20a290afc828c43d012bbb8400830b42c5a14ed12068d6ee3d720c6904a887a0253770c2d0fe4891946a061d190bb68d0324d7715a50fff85914148a09171a0287ada59770a45049b892ee2b4a0c2d0b2282e14108a15e70f478303c78763a3b0f298254c3aa609130e898224c2ae60b8b0b39854cc756a21db04d68d8ee2c3a091d0b7c4e8ee100217b105d88214459793c3b86168784c2a260c9304898744c152616330539875cc18963ab504d6829a43fd2161d0b7c4f76e3ffe21db0bce8292c3c960913044988cf243b708010ff48206418d20a290f404eb6e11660cb304898744c3c26175304a98d0f249b71f3b15cd88eb251b71d2b0b5582cac3d5608bb1c344dd6e1942154093adc56942c8a084504fd8d0f4120d3d5b8add82cac3a5615bb05dd82cac1956) (ReplayFast.packedGroup 6 0x9a5044289832bc4332150acc5b8863ca62fcf0aa95d886114a38bcab10c22943eb1662184d2821943cca1d650bb28ba645dca15cb0fe58244c15261e533610c2b4c98430bb1396085ec2a8432e990ae58244c3d162e36ac10c2b1473bd68218f0982c4ce04309130b8987a2c17963a14bfe0c2694160a1fd105d853f06145a1e1b0f3d82464184608230ff68f5c2d78316d90ffb52f06f50242810ef29fa02c7830c010ab88260411421e11044482782eb830c010ab8855042b821e110fc485842d3830861050087e82e3837a812140547062ec22514b0e0c28f417fa1662bf60c58345c6d5ec1862c87462dd831ceb194a53b06185a228f185a8f9fc13861fe92d60c7bb47bdd6ac184d2823845a5d72c18400825c460b6331b0f785f306100209a53a4089dac5dca674104898794c14e614f334a08239410a22e990f408772c18d21d130ef4890343ae617391d8759d06100209a50ab98572c5d3232ff0472873cc15e61d130b89859cc2aa66941042887ac43d020c690ef485ce415f169418400856c417a21e810514877a42ef208b8af20c2004185a17530fa98234c12261d130b898794c2c660a730eb982c4c3f6667811f5a8ba0c6a06091d0b0e828a43d020bd10ad885ce413f168418ad88b4f4597970418bd4826943a1a0a5113ff85ec465fe1e530b628244c69fd67818616820643fd221db0b149620297031d0d1a7a5ce06134a34050e868bb9410ca347caec0c5a3465296d818f5e82f0ceb0309030eb655606105a658184d2821946de979818b2182012b30315a50f3d855ec16560cab0f758796c46197e818ad285b9461e23f0d1a5c5da06145a0c2304118240c7ae17a81847585bac16561eab059d85dec16f62048a140cc0e42ce2173112448be244091748193b58bb9443b564818aa187cc418097881970c828b2b1030c93053482a4c189609aca840c26943a0a1f0504075fc066ed61fa2af80c2694158a276b16755dc062c221e10ab80c5f143c2967018600828b43c32091905b4875a45331730186118208c133a2358a180c28b43c360cbb18f25b4063a361e18a680c7ecc3ce62b64aa80ce4dc900165018635825ac16561eab059d87eec4f01710184b882694144624650492854943a321ef10e918f3ac3add6601a900874ac2d560b2b0f55856ec11762780a900c8104180162018b8882c4416c215e11320822cc122615cb174c8cf1288030c010ab8855843ac21510a400c28b4123234e91a7258006105a347d0f458f77c2b1537ff92348588a4fff09a50432879945d322ee50ae587f2c12260a930f298a7fe15a6343c98ffc21443d0121ff8ab88588c109a0a4d05878540c459d2aff9f1c8308a65ff3bdf04d248bfe100217b11e5e82ec269ff09710ba985ecc2ae61ef10ae88a0142c72373d10af82ce43bd12b7f8ad28cdfe2c8a324e91bfc25c42f620bb10fc88f8624aff09db0aed832ac15562461146a4f9fe3f1616cb1d3f4d9fe71ba320d1d3fc8a3c2b852a7f84558c7d46b19227f8ad2858542dca1de50ff28c1f463be26fd0af5481fe1956166a9fdfc30046de215709bdfc3004145a1f15044a87d52677f09a50ae2878f42cc52dbf8f3888a2c3f7125bf955f8332c3d9609cb04898224c15261e130a9982d4c44dd2abf8ad2830b42b8609c30e7e87bb42bfa1703040c8dff4132e2d1f0bd882ec43b2e1d910f68826147ffa0a789e9fcfd542b352d3f983e85c426a7f0c2d051182e2c2b96379e989fc569417ca3e01157e85e626c7f1f8b11478f86a747f15a50f728f804546a08d89e1fc2e2c12262bc29a1fcd6f41349243f944182d4a707f1fb10efc831e2607f0801061682c4c3f161e810a94826b277bf08e51772853cc15e63ddf848985c4c2ea615531a1e4e77e134a16d910af4c77e2b4a177b0a7d82cac3d56165b0ef58c1f43c2932df851187c0c3a4615cb05e587f2c1226171305498794c16262cf497afc30b414461753046982b4c1226171305498332c3f161fcb04e18570c62bf1efd17cf4857e134a1e2518cf4b97e2b4a08250b01831e274bf1f490fd84a97e13963c5f054982d4a78bf305b1a4d4b17e2ae215a50f0a830143f8a2a20982fc56942c261cdd05e14be7e2bfa379f8e9187c0c13593b9f84d285c14190a094f158c82a3a5b3f1fc10ed44d67e613e3a9f167e4e67e7b321e1894cfc2a0c1385319f84728bb9415e62dd91d1d4da7e180208a10b0c4ea7e145a0a5d1b8f4ca7e18d6096b059587aac3f76249f859d85dec7c02309f8516829f43cfa089d1b8fc2d743ad9271f8ad287b9417ca08150b0a8f68a7a3f2fef0ad24b47e144616330a998244c112615cb0f658570c13860c830b418748c15fa3c22990fc569458de16229e0fc30b4144615c304e1857f43dfa0c830b4189aaa7fdf17130fc54bfbe3dca0be5040a858544f7a1d1099f7c753c115e20c89ef7c5c7413592def8b01821e26bdf15710ad28588c29ca0ca50552828243dd61deb059587aac2b3614fb043c8f3be2c061fa29677c5694145a1fff0b368251c2cce0c9f04cf8584c1472392e93b7ce59417993b6f861e8566256df097112b78288a46df09710ba98774c2b121ef092b7c25342a9a33e894b7c78543f8a0a0890b7c56942c2a161312174d9be143614e915d14e9be158a08e49537c794c2c66226f8ff48f0bc10312c6f860987f8c3f45246f84d2856942c461fff118d8b3ac3bee164f045287854198a0825047287e8c6d5e1d630f92496be12e209a50484877142d8a25769f57c79442ffa1eb89b57c25c413120bcc9d57c55c43dd61e9b05cd8282412723cfc9a57c588c3f460b03062182f0a615f30f10fd8482be12860a049f97c2e2c3f160c4b048985c4c15261e5304698324c68792d2f84e2874226a5f0b2b063585c42725f15a505168588c2fba1fdd0ed182e8c3c2e0a7d0fa4859144f19222f932c82692785f224f04004b0be2e3a1fe89a17c7c7c485f0b170a9782b1c3ece099f0fcf8d6c25f9f09130b898572c779f158b1d0a4af3e14460c63040148f3e2b4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5df18400825c43b960bcb0fe58744c2e260a9305e982c4c15a61ef10ae8856c4640a08510ef087a02dde36e2134108e8eaede315a50a8182114184546f1851e8598af5e316831d878270ad5e30c2d0fff830d44ab21fd4b178c7b0c3eda09c2be78c25c414460b4d1c2c533c6185a0a2322b88570c2c3a09ad0bb69c3c4726a1d22b878c288c3ec60c831e3a878e47aaa17a0b7b8c9a6c2b854f71840085e443b622d3d051085e82f6e30c630bea56dc6185a0a23044182a0ca6e31d23057e826b286e353b1114787e2c1896171305498234c192655b0a2b8c30b462be0a22acb8cfcbccb6169718aa9956c292e309a50fff8245c3d0a0b9ea0b8c28b412ba08dd0eb65b9c62d6a6820a738c335449b61ddb0f55989c28ce33e010bbd823ec16560cab0f0d87cec726d6271858d9204284e31e530ea982d4c6ffa0913044982a4c1716153304e588a3c9e6168718f5a87dba90e30c010ff58326c3f3217990ae0856a2bf6316eb0f5582dea9f6308eb3d4082cac16767880a3d8c588c2ef639151d575aec62b4a08450b2287b9aa7637731152f952c4171615c30489858ccf96175b18a868cdaaab63090d2610596c6451e54b0a2d8c26943c4a7040acd8c25c4199609cb048982a4c3c26175305a998ac417616eb185628c2f43f9232ff04d6877a4124a1d792f2087db4539e1ef0a958c7ad4c00162b18ae888bfc3de17cb18616820643fd21eed1e1f99342a9630c2d0511898f47e5e09c30ae1857f43dfa09ad0b8e87c0c7bba1d22af98c244c2f661e38a798d93443fd1773186168288c54be15c304e182a0c110609ad057e8748c2b960bcb0fe58244c2e260a930f2982c4cd84165318616853b446ee5ec10ef45a4c612e239b70aa68794c12a609130e8985d4c3da61ef13b18c7e44d58156319c9a888bc146a7a31866085542b46309a50efe949443d721ec30f628d4fa84631e1b0e8d82cac15561eeb05758c3c43ce164318600828b43fda1ea9040e8bfd43cf61d7b059582aac3a5615db0aa087a8411a977d18f9d8bfa4464967d18f0d8546c3a360b2b065582aac1676177b05dd875ec4ee227f5043e5b74612e20c2d24a897b4410326d5104d6821543a3a171d0434859a4196a1ff5054487f82bda3080104b882694185a1fff04f4824742f3a1f6d0b4a85db411ea0a350f04833043d0214e10aa8831a4158a4d00aa68d2f042b4964d186168570cb58209c2ac68c30b42d2a1f6d0aba5c34651ba2b62a868c220c138640d18400825c4134a0c2d051187ffc3a4608830f61827f43f3a0855050e87fd4196a3f03049082a24164a1fe0b6a8c5a5412e20c2d0b14878a43dda16ed047a8ed8c146949518400825c4185a1de90ff4853b4135a1e1d050e85874196a1ff5049082a243d021ef10f4a896bca38152518b4a87ff411e9425184748aaa2f8a30a23041687a2c122648512a28c788c743164518eba855d43bfa1550ac28c5694102a35b0a428c288c2b963d033028c220c3a454051848c8c4dc55515f9185118570c138616fd1a6a55e462dfa2b6eb3c8cb5a43be94791a9c887f5c2cde24f504169ce463d6a1ceea9c8c2004185a336b0ece82e7483220ac9171a858cc12661533048985c4c112617530ac58754c46fe0bcca0c8c2004185a33830a8a87454162a1715358892a4412261e8b3248820b2952309710ba98582c3de20b4d264882ec4c9226e20a648c25c4151217353248c7ad43a5d449186168288c3c260b1306498244c2e260a93066582f2c1896228f0ae18270c13fa16fd1bcf51c4613fa09acbd88c26943f222d2eb588c7e442f623ecf0eba54c4679421ff6b188c5704b9c21618be88c3004145a15411a728da7aea2308ed04d6554463c261f1317728244c1126163305398d40c10e63eb4b088c74343d8d41118e86827eafc230b072708578462c2e090d0f7753846769e0936bb08c5b6c2bb60b2b055582cec3af634491113528462db6291513ec548463a1a160d040b508462f6a39771feb57046e82209a4b608c26942d0a4ec0ba08c26dc2f3e168515be51046451e2f5ebc08c59cc3a260acab408c5a34e3814811848c8be6c3c31501192ba9da043af662e105558be6cda014fe1844282c143e1e2b19052751f862b963a14bdf0cc3f43f715be18b1187c3476e14be184d2875948e4153e185289db82c7c31dfd0ae150f863ed21d6cbef0c25c42ea629911af253786145a167d1e508a16acbc309710ab8856943f8a0a09064487bc42ea60ad3048982a4cadc15ee185168588c15c66d80bb70db8842f6156e18f4587f2c742946e18ba982b4c12260a930f4587f2c5d321fccb170c75ec15561d1b048c573862d3a0ae8b670c30042a8263c10f0c55386180215710ad28588c1676173b0f9d82cac3e560cab06358786c10b615bb043d879ec3f5609bb0af5878443c3208a127308e404eac20b2306128558c1412087d0508876f2eac31571051290c0413e2087d0bac85842d2c315710f75891f4a2c30a110504585862e1e1e972b905f986134a088505828203a9cc30a2d0b11856b42d3a099d1a5799e8410f96a618600856941676173b0f9d822ec49fa0b2b0f95832ac3d560c6b0f0d8596c3f5615eb0b558786460fa1e110f0a8228416b275c0afd0c29ac653e1f2b0ecc8316c6ffd67a18f3182f0a8f430c0105168a36c70d20b2b0bd587bac3d360b9b052d87aec2ef6307d049c9ba841956081b0a8d8f5643c3209190ae0876a42a820bed04508ca7c16216ea18600855c42b4a16230b358796c17760b110f0a879f42cfa3ca10fc487b8c549216110ede822843e4220aeaa50ce1a47b3644a1946d85c4414d6166b04b58ca7c3e560cab0f5587fac2a361fbb1eac92002ee43207f0a8d55c8649ea082d2390c87d413497b218b11830ec2ef63a950fd15cc86134a09d90ef458c862c662fcf04995f4863c361e18ae90c288c3a461d4d1f815d48646920cb4aa90c57f43dfa353ea290c748c11c62748ac90c28843b61692184d2878f42b8a1698a890c32243de16121948a8786a8243) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9104c882d9c95317939b49c85374106d69398a6e879bc3e3e0ac70a9797aa2827315a50fff940e4188e1fa70fab85abc3c3e1f1f0b0985914aa227fe904c6826d43e922afb318c8308c2c661e3313b5873f412261d1337cc85d4c3a6615cb06599c402a07315710ad28588c3ffe45d90ba287d14110e1727042b87d3c2f9e082f0f17854bc2c26164531ecc263487b309b53eecc56943e920a39157d87854444e29150b2d517662b4a1fff35ac8767c3a8e096704eb85ebc193e0b9f0b2295444ffd2098d326c98b643e923dfd157d8cbecb212164f397487dbac5b316b50ad287ffc3e926811318c857bc2c1a6320b26cc56943ffe1615190f85dec11f614fb1efe82cac19561eab0b5a823ac11561deb194a857bc2c1a631912b28e232d6b30a2d36ac859b43cda094704cf826d4131a6ba8b6acc30042b4a0a2d2dcc9aa643f020a6d041b8584c2c8a55113ff482634136a1f49362c8765cdf321cfd17fa879ec3af60b7b059582aac3d5608db0aed85bac19aa16710f9885552d8b3097104d28288cc63216330f1989dac12261d130492854942ea615cb0b3987bc47d5e1d22b7ccd340441ca1713105e82064f2322e82bdccd4724c9015b99860085694145a1f15044a829bc3cde16130b22826d42b4a16232a889ffa4131a0b550b6d8276c2bb60b2b065582aac2ef60bbb0ebd8308cb5321cf70eec879f42cfa1e63154a56a6648ca5318b54cc26d4c5314a998ad387d249f620c70b14cc5694145a1623378c87df411fa0bad0b9187e7c2c2623cf04bd855ec3e560cab055d82eec1472173d0f3e57c66131a2afab78cc5694ae327b190fb355c662b4a4b1905639ec662c265b198ad2828e456fd4b19a88c92862e6334de90ad254c66c23263198400877a4417a0819174187ff4f23217130f398d6ec9a01791984d285ccc15660af3329882392a2333449330c58466134a0a230b1989dac41ca0913059285ff46e2966198f5a918662b4a1f492c288adfc39dd4a198ad295444ffd20a390ad2830b43e92585115bf9d7a439de0a0d397498c84105a20bd040c8562c5d0617130fb693402ffd309a504328ba644ed615cb05e585f2c417a0819048985c4c11262e830459829cc3f661f331d5a8a6ec3c714de98b098adfaebd309a52eb482b143f9255111a248569456fe1f490e779cba42a9e1d8513c6896c465f61e7d0b3e8f284187a3c210ffb88b2440fe6200b974c2694144624652474858cc3c66276b04898744c2a4a1d330ae5832cc3a3269210e91523a6100209a5061699e043bd220bd06348ba0c3d02176d0fb08566411660cb305598244c3a2617130bd9873cc3ce63eb50472575a6134a15a51a248adfc2eee1f49192087fdcb7521d850aa7878942f525a6933c0877a42c522e832e348544c5dca1d13059c875cc761d5a6984b8826942c66276b048985b142ea629911102571a61002097104d2830b4cf021de90b14828a45d061e81050e8787417c23541110289fe42b66091305a68744c29e61f5304729eea62d8a1ef0add4c96c45df96ba98ad2828b42c4617dd0fee8599c133e16130b2287ef42b760bbb0595832ac3dd630f112fe5a6a62b4a08150b0a8f7f47c0161a98b2295342835309a5056288462bd53159d0a6e922a4141a1d553d549d6c42f3d7aa9bad887e7c3ece099f174082cec3e7608bb0595832ac3d560c6b0af585aacf392177739c887f24c6420818a454d42a4eb621f9ea854d02a4eb621f66a054d7ca4eb62099eaf94c30b414462e81059d87cec11760b2b065587aac18d608eb0af585aaca252157d0ebe8545c2f3e16c31878938a419961ecb0f278244c11261e130a998876aa25375b10ad282c5c61e24e29051c918a29c5315710ad2876145fd966298f5a87f9a8c53097104d28288c2a9e09b53ce485c44cf021cef0bbb82d842c661e33056287f24be02246504898744c2a4a09251a2a874cc2b960cb30e9187bc43a323ceaa7e4c569429ba16451bf859f26185a0a232ee4855f416fa1d0d052885ec412a61d130f8582dd2bb93640938e487434d39175c98ae58ae64bbe165c98f75859acf39315a50bec9c022d3931fff295887dbae39334493f6454726581a0822b0e4cdcf475b67d88bf64dbb24e1120cceb764c5694145a162333a4859b43cda17dd0fee8768c128e166704cf8584c29ba087d0add82eec3f760b2b065587aac3a561eeb04ed825ac136a176f295883004141a307d2fa4c2c442e220cd5056a877046eb567498ad2828b42c464a4904b6855b43efa08fd04d18231c16ce0bad0b9187e7c2c2614dd04da9a524141a52b10a775a5263b8649498f3d825ec2af60b2b0f95832ac3a561eeb055d859ac177666498f3e8c1f416221711200485cf2949362490e8694ac43add62498ad2971242c267408ae24c200412e20c2d39c4856743a1a3f2f1b9e820643fd216290514826b42cd21e810f0982c4c122617130f298234c2f620bb10bc887ce43de21689197f5ce26e8126c890e8694ac43cad7d8984d2830b4158a1fc9105e8cbfcb312081931848ba0ab313097104d29f304bc8209250f7885e44c5121de90b19878cc1266153304898744c2e2608930bd9859cc15e61d5319da58a263af208f9045c8a6d42b616c89aa4487434a5621586aa44da2243a1a5888a244c26942d8a1d08ac44d4ac43d4d6889a84482cbce1131d0d295854226a21209a50616874347e5e373d1d6d94ac414ee4d09056287f24617a0979197f82064135a63098fb69f42286131eb525c05f4269a0265310b8985cca9a13097104d2830b4171e0a77375899e02b21315a505c28208c44f60c22a884c26d4970215a50f5a8743449ea4a0906468e91c3fca0b85192082e3c8b620af6a504c8964179972098ae582f2c3f9609130b8982a4c3ca60b1314ff5d0265fb27391300059026161a5970a204c588c1536177b3f805a0262f5217e113025c02660fa1711058890026180215710b7087b847a421540bbf8c3004145a1f15044a83254136a0b550b6d8276c16560cab3d9082eec2cf9) (ReplayFast.packedGroup 6 0x14dd2b92874143b2e53958ad287d241472744536e29509492494d958ad2828b42c461fff37b29ba5412da09a30ad18231c16ce1d9f0b098263429ba41f8b74ac7ffca12a1d4704b3820bc2f5e1e1f064f8223ca52a729584c69f5e2a52b09a50fff82634c0f24cf90e828593c97727bb922fc879c42ce20b510fa882cc42a623fbea84ac56942c264714a04ac7784e7f17f158ab88588c2e8a1f45044385c9c2f9e43d8a38ac26d4c6297b158400825c4678a17e105f089b643de16315b80a83004134a15a505168d12459de42150f8a822543d0e0aa70fa785abc3c1e1cf70a6e826343e92572505aa8741413b61d8f0655822942cd61e5b36e282c443c2a0a110fe29d292842b157104d28588c29ba098d2b92874149dca5b190ba287d14110e17273eec5c0562ae21623042c9ef942e8a1f45044385c9c3e9e17cf0a6e82634fbb17be59677853749bc96be5858887c8448c173e58600855c42b4a15610eb098a943e921d10a6f2c30042b4a0a2d04c6907943e2a08950f43821043e920a3912bf82d5283cb09a52b9287414b9f24ee58ad28311c3f4e0b0f042787d2418020a2d04c692394165608eb0f3d8208c184609430481875b411761eab0b55859c43ce20b3112d152396145a0b3b2f8c8208c184609433ac057d96a3821ef0b7b2c26943ffe1e6f0f8f82b1c2d1e0b9f0a978267c3ece1f9f2b9287594174a1d050aa79b5962b4a1f49051c826d44f1a585112d8873bce7225e6504168283497722e811c3389be2bccb09710f458262c12261d130ba987b4cf74a2e811e50859f43fee77a50635859ac3cd60b2b065582aac3dd61e9b05cd8296c3d761ceb04ad9fe943f621d911e889ab04a2417fa58ab887b442a6235e93ef05de962e220b1105b08578467897ba58600855c416761f3b045d82cac19561eab0635823ac2bd616ab0b8882c4445820b610af085504678a0ae128b087fdaa34b38250ad2586962b4a1fff04eb8584c106d6ea58e988fefa9d4b16b504165da962b361d9b059587cac3a561eeb0a758ca52954b15a50fff828e4193d62a58ad287ffc14721d46ae52c56943ffe0a390ecf5d29618021571050487bac2bd61deb0595832ac3d561e7b0f9d853ec18463d7b04dc876e410824924ab92c30042b4a0a2d267c90114139215c90ee482f242ff60bc7042b87d5c2dae17d705c08265c106e1f850b0985374131a79c4a492c56942c465c250f75827ac3bd60b2b0f9587aac11d6165b0f3d87dac29f61e1504118308c4caa1fa305dc8590c19620c70ae12c55c42b4a0a090fe290092a84b15a50a989809417360b2b04758596c3cf665c50638580962a621ff8a012c55c42c460a0905a887ee42b361d9b059587cac2ed6177b0a75825ec4caa0c7104118308c196216031ab25b7162b4a08250b01966045fe965c58f0a82ee4184579c58ad287d24147209b524a291b14cd8a6ac53f62c55c43f1217890588859c46a4a166ab362d7314d58946c58ad282d443f8a2dbeb562c55c414121eeb0595856ac18d67cc584f085c42b98b09a5064492d143b2e48c50f1285a5c14220b11109e87d62918b09a529a2827144ed608e51675853cc39e609130e89874cc2f66157305c5832cc2c726844a5a2c54c455aa1670a9a2c25c4134a16230f7885d4c122614f30472833144c72598118ef8758c79de0c22a4a2c269410ca1e65174c89dac2b961dcb05e585f2c12261d130b898224c11661e8b0eb987ecc3f163e1b0f99858e4d08a1d973a229e1143cad74458ad2853946bde0b5116df5e11697f27ec10aab5a116761e399b17418746446ed60458b068555a808b15710ad2946143d0e0aa70fa785abc3cde1e0f0b2285374131a1f49051c826d46f7e16db04ed8576c16560cab055587bac2cd60aeb0588879c42ce20b8912605c61613f21d8ea8c2c5694fc0a1f1f056385a3c2a5e099f0fb387e7c3f0a15a50fa4828e4136a5851224282834151a17ef2a42856747c3617130ac58e1daa90b6619304291862890b4bb91740998648c3238670bf789be4c10b1e4d341098c84619e46e1288287f34711a1e8b04c585c4c12261d1306298222c2d16164b0ba582e4cba0b160b0ec987b4c3fe66dd0aa82c2694144608e51465857142fc2320515c28748aa20b09a504328799484217e058ad2859142c267005062387e9c143e0b1f058785374131a48050fa4828e4136a2afb06118889c12060b3b0595831ac2ab616db0b8882b5443821794a402c334443fd70058ab89bfe43fe20947046397fe629ba5cf8b7fcc55c42c466df90ba287d142e4e17cf0f1785374c7b14bf98aa19ee62e7f30c310ac454fe62f6615730b1c82be2fbf30b3b0bbd8f5eadbf314dd04c6987e4b9f20b6720fc517e611d616eb059587aac1676177b05bd8f5eac3f309b535d4507e61802157105168588c3efa0a8f17fa879ec16f60b2b0f55874ac3dd616eb1878996e2c5f315a52a6883054d0215cf984da96c62d9f309b51227533e62b4a1fff0ecf8751c12ce09d7041785ebc3c3e0c9f044782e7c108a098d3ebc981e4c2f22e990ae582f2c122617130f458f86c2b3a68110af7858345c6e1f6ebebcc30042ae215a50b0a8c87c2ef608fb0a7d82cac19561eab0475822ac3bd665b8b0bcd81e4bcf24bb93ddc579e63ffe3a4f340885ad42bde160d1a3e8e234105a17130f458262c18a60933044585a2c3f16164b0ba58244c3a260b930ba98582c3b261ed30ff987dbc3c9a6dd0b03cc56942dca1de5060a8c3c47e1a59810ef59eee4446a3d7abddcc28b42cba175d0eb652ee618021571059d87cec11760b2b065587aac11d615eb0b55996e62ce21e7105a887d4458d169b984d285694145a0a230fff87c14158a1fc9209c856747c3608190b89878cc4ed60bcb0e89821942ce679390ecf8751c12ce09d7041785ebc3c3e0c9f05cf85914131a165d0bae875b416761f3b045d82cac19561eab0475857ac2d5630f10f38938a43b22164f0f5c854942ffa1d22a99cc31ac2cd60b2b0655874acdd816d398600855c42b4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb04ed8576c3bb60b2b0f95832ac15561eab0bb587bac14360b9b053d85dec3ad61feb0ecd8796c17760aeb0ebd82c6c2cfa2aa9048c876a4ecda098d1878879c42f722ff4bb36c588cb8da1fa3057187b8c42ca082305e1832342b721db906028f85411615c6d8ab8856942c460b2304128580c60be0c23064687a342e860bf90bfc8b97c6a6e1e14bfd6c5694145a16233d5685f743fba09470b33876b42d6e1fbd061c829142b761dbb05dd82cac3e560cab0e9587fac2a3609db048c85dbca35a098d0f0b91ab4bd5951ad86008335415aa214716cf57ab6141a0c8d2390827bcad5b2bb7127a971528d5b4fe104d25eab62b4a0a2d0b11962b43efa08fd04d18568c118e0b6705d685c8c2b6e0c3905229252460bd78ad987897c62b15b15712016930b4c15a08093c16582b62b4a0a39321685694b85a6b2d0fd38285c131a1f4911928abec444d6b2d9d238a36c141a0c8d04c687b1c102e1fe73696c79345c6e1eb50f458262cd04246e104898744c49b615cb0f698e1a45d320b2b0f758c1f4c11a157104d287b9c894247a1056282d8411127b15050497e842dce0a110588570b6196e2b7f0e73530b62b4a164505228739ac85b1de72216c2634fe29782d8ab8856943fe209fb04038263418723a46a016c55c4134a15a50558937d4120a1d6505d283194110a0b0523069cb34969a1ff10403830e42b0e1eb51d2382834191a6821041682e1c3d16098b0f269100412261d132370831ac12d61d330f69820cc19660b2b0f5598e3416761fbb0e8c99e342c0d72cd8600855c42b4a09910ac882fc43f8e0927061c984443d4e15a50f5a9a084105a1e8b04c58244c3a263a470ba987b4c191a15a731c68309c114a15690f0c883543ff16b4d906a82812969b15a5051c87434871a15370f1b8d1d4748e0c8d1d81856942e6e1e4d0f5a8b8dc8dc2347d1c4687a2c1316171304898744c18661d330f69832ccc71a1d19051b82294889a1e7d0b3e99e34187a2f350f9d8266416560cab05b0831ac2bd62d3ea226c56942b7617bb0fdd82cac15561eab0f758256c12d6307d0b888785416c27b1132f059e363cfa3ca1061e8cfd41332169905b687d841651638daf86825c2871b5d8d3b465f63651b6608caec6c55c42c4617450fa282314141e098f05168a36c489a2eb71c34879f416560b9b1e72875b42bda0bed197e5da36fdea0c8d3346ca36cda1a09710ab898234121e6075126d879345c6e38692a5091e848dc2098b059582d8411121d130f75828243da60c893d8887bc2c11b2eb70f3e9fc36ee1a167caf86dec5411c246550f785dc362c4624db24088e1a43a360b2b055587aec2ef61d7b2f7087e8c9bc21e63182f5b4362f1e150f04b7891345d6e2b190f5a8e1a4613e167d0a8d820b416562f35065587a2c3dd616f70b358244c60fa77a4a306c56942c4617a3062387e9c3e460aa3065b82c3c109e0c393c06832342a863da704118ef143af5780d946d8ac64489a2eb70f0d8246c1636309f0b3e82cac3e561eab046d87aec15761ddb0b9e96fd6180215a50516856b43bda1f550aaa876f43d420ca13b10537d69f6a15a5237a99bd4adea0a390ad297bd4fdea6cf90b9b82114a5621636bf7adebd42b495ef58646893d4734676f59111825baadeb0a0d2d7a59bd63a1a4f74a37ac7434e5e97af585228e91ab5eb15a5367c8291451e972f5b7ba85692a5eb157104d2856943ffe16e9362a95dd4181208570fa785f3c105e1e2f0a978779c2c260a850a6e826d43a1a4f7537bac28e4a2094f75927a8888c199d577584d287ffc9aea15e331ba8245c150a1fff218487dbac6eb15a50b0982c5c7e6a6d75b9c892e029aeb09a50fff9a9d4106e1e6f0f8f82e7c162e099f0fcf8fcd4b4ea08650f328ba64179617131f0d85674689209b517ec90842b4eb2fd923c85a9d62b4a4075048282114170a09a5263a9aec4c8ea09e6a63ad21d43a1a607530b0591d6158a1fc92a88906d4e5d21fe6a43ac2694158a41b533e4581d63d6a090ea03ac2694cf6a0a17054293ed63a1a47212bdad0c243add67b584d298ed43d8e0a85308891c8449ea22230f5358ed63ffe5ed53f5a936d43a1a0916a6dad96d4d36a1d0d0f0b596d63a1a1d16a2dac2694158a41b538e45a6d629ba61b50e86946d62fce6cf8b0dac743429cd41b58fe49ffa2fd6b1fff3d5a8245c29ce17e70e8b8785c29ba6cf8bd5ac2694150a52b50432879946de952b585168588c3ffe61c920ea9f4d42cda17dd0fee8327c3b5a1f0f0a6e826d418021fbd0add876ec17761fbb059587cac19561eab0f758756c13b6157b04b59dbc4954a307d0b8882b54866b1dc10bca5f4d62b4a1fff281a8767c13ae17af04479c8d42b3a7bb91f0d82cec3e7617130595832ac11e60af30ac58596c2bd608fb183e8eb0c46361df70aec891ba946b16b51d0a5c8d6c46a16b525c0588d618020a2d376a928444aea76810f3d950d616561d2b066a82b543caa16550aa082e543ad9503585168588cd7aa096d0ab687df411fa0bad0b91972942f8609b50a6e92522d7ab09b5392a85374fbaa09970f078913afbab75d512279b75697024dd58f5a8795aebab0c010ad2828b43e2a08950f9782d54147277f10aed8580c55fd41d5927a8888c2b0d5ed585069db52ddab1fff392a857baedab09a5396a82a14191a7ad5ab9091c84e4aa4ad58f5a825bae5ab09a506168288c191a08170ff3879345c6e1eb5237087a2c1316158b186798c84d04209130e8985c4c17261dd30e998582c151615cb04958764c10a61ed3065987fcc3e160b4b06158592c5d326dd105d283194c2aa6ac1047089914f62a1d230e8c82a64185209ad04c18af32c2ab080104b887bc48caa1d192b2a9d956812a1e80ab2ac20a43ec20a98a32ac2004f62a7de10fb0830c43d0172559cfb8e68aa4ab15a50f0a820147eaa165aae2ada4c417996c558600828b43ffe0ab134dc946949b2a09c90ae482f242ff60bc7042b87d5c2dae09d70beb87e04132e083730d282694131a) (ReplayFast.packedGroup 6 0xb3b33805508e121670210a855108e3c260b130f898244c2e2608930bf985c2c3d160bcb0e858fe5487863a14bbe1c79ec12f6157b059587cac19560b3b0ff582eeca78739372400879f287873a590607829443ae96dc38f0d8546c3a360b2b065582aac16760bbb0ebd8db3a938741c30ad25c70e2ae20bf10bf89e30a838723250f0a8dfe4ed856ec3861197ec43ce176c38a8d855ec55527d43048c5eb0e5d3215cb3561c244c3d167ec0b961c77cc2c1616d5059a85cd43e7a15e10b3e887f4162154c3b3e88aaa49e860918bc61c7b1c537267d1047585bac55520919059587aac16760b7b3ea153d0e180277d13ea1879ec16f60b2b0f55874ac3dd616eb1878879c4f43a1670bea1dcc0414595d438e9187714c3814d438400830b414464e430f4085d043d2a0b41047a828d418c61ced0e91826b4117a0855065a5390e100209a506168288c14420c550b1087fd4196a151d134682d8c2f061e250e829541444094c438e9198704135954438616823ac3cf616710f388308c10461ed10ec8873f42e0608f50ffa9be0e2d2a085504d65de0e100209710f2698e343a325383047087d84ecaa1ef0a9c1c30b41446099914aa858f43a4609ad045e8260cba4165838fff97cf42d6a71833f41826d4193d71838fff8e4943b6e0add05cf5fa0e3ffe7a8304da8767c13ae1e1f354159a0e15521d690aa05ea0e3ffe09b50bd75aa0e134a15a50fff9b80c2bc60815050a85854136a1d4704b3820bc173e1eb7190f85dec11f60b2b0655823ac3c3608ab0f9d99c04902209190f0c877dc111e17c9189b82b142c9e1e250a828bb9411ca14f30e7985bcc12261d13054982e2c2b960cb30ec5928d43ede0a0d32de95af4122e08e10b3887b44fbc16e038fff902f4cc0609b504175980e940646038ad287ffc147208390f5b5280e2ae209a50ad287ffc136a1d4704b387adc148a59fd050683234131a15ef048b99884105a347d25c082c143d16098b05d283194110a164f04898744c111e17530f6987dbcc71a1df70452855a43c321e1b0a8d82cac19561eeb1c5e8796c60fa0a1114b7567f63ffe7cbd0fb79b884d04273bd041687a2c131609130e8985d4c3da609a50fff9bdf4122e3b7505d283194110a088f367e9f3f6f17a54bd24085b3f618021fff059d822ec4aea24fd059587aac2bde0aa90f0d85aacc71a15410f0c875a43bed6f7d84d2856943ffe62f90fa4857bc80fa088f0562955f463ee638d0a82877dc2c9e08a50ab4999f4c2421e18aabec30043ffe1625343e877dcccfa0b3b045d8fc3440d20b2b0f55826042b560c6b0f0d85aacd9c1667d8516929f412321e19321888f5294fb15710ad28786c2a361d1b211882cac19560aab0bbd8796c3af61e1513b887c24d2c1687d84b882694f62a1d25047087bc280fb0c010ab8917e4977260bd0f389e2f416a21f512408855043c36093112cd5cef6134a1fff0f32875945d3215cb048987a2cab022e37265e596f61002097104d28239429e61cf304898744c2ea60b8b0ae5832ccad7a08e10fb08c9d2ad7b0c2d051182a642b3233c50b1e878f414b209ad0e918560cba417cbd8fff874342c1a4cbd848b98be42bdd54bd8f0d8746c1656579cbc5ec74ac11560b2b0655879ec11f63d7ab05ed81e42ce140bd8fff826d4173d5f3d8ad287ffcbcba08370f3787c7c158e1db705cf854bc133e1f670fcf82b741872593d048282054404a1785058b8bf642d1e67dd3a04564f6134a5f5d146d9af74141a24db0e779ce4470d20b2b0f7585dec60fa67dd041687a2c131609130e89832cc807a168f225082b1416c2703d06558546c123267010be487fdc2b3277a5061e8ca7ae07b166b05dd9de94a621403da4088badc2a363ca1065587fdc2cd677a4b3eec26943aca5104bdeec20b47b6233c4b5eec28b4abba0b3b059585fac3c3616db0add824643cfa0bed28d655776145a28db1c3482cac3dd660dd276e920445d6e0b1b0f3e859f43d561ddb14c353b762d1e7add058b904844ffe7408bd6ecc3c4b5bb0a2d13c6898b4d9ba167d048c82a741636282d066a5b37618020a2d13c6912844c5a167d0ae0856b42d3a1da90f0c8fb943fd560dd97ec8e19cfebb160d0bf757d76134a15a50af1858547c02177b047d82cac19561e1b045587cec726e168f048c87864ce020ac5189b87fdc2a9e15050f128bb9411ca0af30b898554cfcba0a0d1efe8bf62fcbb3a3b1a17579762b4a1fff1c929c0743b3e1d4704b38275c105e17af0f0f8327c3d6e0a4527ce8578c142a1615190f85dec11f60b2b06558786c11561f3b202e82834131a5e1d048b501763ffe3dfd048b87434bc394f9d8ad2820e4cf39579d9f1c9f7e2cf3b0c01051687ffc3ede769d048b82634749e32fb290e82cac3dd678ad18788308c104636fb0f6d8576c3bb61f2b055587aac3fd60aeb058d879c412320bc10ff6876a2ed3b1d0d04d29aa7410ca1e650eb28ea1ad53b0c01051687ffc993a15ef06469284449b65435290e53276134a0a2d0fff8936c813a09190f0c957b4110a0b050447920742c9d409d84d2856943ffe1e1b0a8d82cac19561eeb0b358796c3d6a307d37109a084105a0b110b889ff04736e1e8b04c58578416c2164f04428244c3a2633c5044787b4c3bee7b110452997843c295e1d84d287ffc12321e19240899c04626e5a1cbd0ec2a845b515a1d84478593cfcc258210efb5487618021e1b0b6d8e5ec12321e19056a8335411761fc10f5089862f03b36fb04115607612321e19240ec5aa487c1701d860085694145a16133376827242b920bc90b6b87eb43e2e0c390522828641236151b0e8d87cac19560aab0ecd82aec17761d7b32f6879f2abdb24f51cd1597b6134a16230f2b85cf42ac61e630611821e4141a0c8d04c68265c2aae14e7044299884ad5966ed860085694145a7fad0f4382a9c3e9e16af0ed7829bc2f0208410bd6831b4166e0c3905229bdb289db162305aa85b6c13b615db3876c2cac19560aab0bbd82eec3af62846b7b6cdefc2db6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8930f2985c2c3a163a590e86829443b620b750ae885ff46029730b84d28569415b2510b0a9b827643db20877047b826d4ca020ccf0f5a9242c3fca6600a485dfc54ab261de6a885c5694148a410b84da9202cdb863da73be19182aec1715a52d0585914fe29460ba90e8a454444d5a0b8ad28779cbfe615370522830e4d816480b32c1821dad81709a52405821dc2db208f704da94874db863da726115202e136a521d36e18f69c16560b3b1eac57fce134a0a852bf985d94cde957f38ad29e68c3fb209b506678743449ea67dd111154fce2b4a52e30b74828e4abe55df385f38239c2a2e16173c31557ce100209a50616963cc19920ac905fd8771c172e1d57046b8575c3a5a08ad3db98239c150a78f304d2856943ffe09b5367c87f943a1a6321327985e7417d21ed904ec82a5c64820896b279c292c5f9e164abc79c7ad42cad58f38400830b4fae615150b8a85a1c194e1d4f045787abc3f5e7b7305f3874bc3d6a5b72bdb9d86a42b495b738ad282ac4d9f208450b078ec5414a26962beb9c200412e215a5367c824143fca0b850b2282114ace608910648823c429e208670ab385b1c2d4e1eb50e869d38aece709b51920559ceb4665bb32039855bcd0e616b504c3823bc16de1ea70ac387f9c121e5473252487b344ffd547384d287b6413b20af71920829dad0e708ef05b787f9c121e1d0d29f0501ceeb660c170e8789c5414a217b10aa985c4c2b161eb517a756ece134a1f0705939f844136a1ed904ec87ddc64821fb6b6d9c74348e426000bad9c2694185a0a23389995acc2afa177d0a8b8323c3d6a1d0d0528980043cca31ceb759c269410ca6863174c55acec9661eb504d2830b4e9661e2d05968585c189e1d0d1d6182944c00217b10bb28b25ae96758b32571827eac9676bb10e8687ad4c2c158b384da82694ea6608650f3285d945d3241b516cb8bb944ed615cb0ee585f2c3a1a611104898744c112609e73c31856cc3e6621db19208546451ce16e6ba99c2694970209e70f639e18c822632410f6c85b9ae267080104b88298412c20a4705a387bec3c0e15070f5a8743414a23ed723e9568ce1002097104d29074c14c21e6104b0873c415e20a4705a387bec3c0e150704c38743414a21eb523e982f8c3cca1765174c8572c122608b30bf98252cd5e267d38fe482a628fa709a506168288c105a320d0f458262c12261d1304858572c12561ff30f858e964186a525105ba8318c135a1d230a92822f42b062baaa0e9d034c2ade08cf047782dbc121e09710ff382e3c3b4234050e86829443c260b13048985c4c2b261e530b69822cc14e614f3046985ccc17961db1174c9de8c2ba21ce1224487bc281a71eb504d2830b414465f93372991e4c2bba1ddd05ee82cb42c2e170f062785684680a1e130a898244c3a261e530f4585e4c2b6615f30f058743414a21db10416829542ba217650f9a8e33c3fc16e5384b88288c128a15450ea2830bc2bce0c0f0f478d014136a1e130a898244c3a261d0d05289108c14e61d73054a82ae411720ad50e7e87ba42bb616f9055585c0c3af61dc2afc9c305c680a1e13048989c54cf271e8b17a751e4e185a0a233ac9855f416fa151706478d0143c261d0d05288244c2e160b74bac9d164cab2734050e869a0828b2709a504fd9aec413ce1ec704da9ba4c3db209d90b738c90415cd6e9384b88269482260be30432879945d322ee50ae58772c179617cb0fe58244c3a261713044982a4c2d2616d3045985fcc12960bd30ad987e2c3e660ad3398982b9c2a3232410b7385ea42cb21e590bf082f842a6a1ef105d085d84d5e173138400825c43f925ae30f789944c3ec21e81061082884640965138616899041532163d0e8c826b42f5217e1065e87562822709a505119884c158a53e304168c7dc3d16098b0a928244c3a2615cb06159698c3a45621384d282b9c648216e70bd487894bfc617cd38098244c29e608e53409c7b142d8a7cf0b809c74cc136622050a8c874d4719d5fe384b887a2c3b16091305498294c2ea622050b7999e8c15120be10b1854f8e134a0a2305629c78c3d16098b0ec58244c3a260a930ae5830ac2de65a632ad19fa8ae3c709710be682d34adc609130ba98572c3de208e11cc255b8e2da6082b2d319f3c4b5c708e10f288742295c741112b905cb8ec2225720a971c5694c9c646630be3826dc3a6e08b73c715d38edc421db0aa71c2a4c12e564e38ad29198c2e2d78e3849b82adce1c60905367c5c38e2b4a5e632fb19918c18721736afb1cd1243d6a15a5273185694fcc60ab13b31820042b4a1fc7147a9b3e4d0426e213531821142c6e542305288e9643b620a210f4087a54d2c71d7524b1c5c2c3e1609130e898262c8fc17e63a6169998abcc715a5233187fea9cc708073b31c2914ccc55663ae7c827eaccc709b51d235198e148a6cf8bd31df3c43b995a638bfe8cefad4c762632a688739c51ea5720b131c5694170a16450422930b43c6e28f53778858dac8c709b53f7a85cdaf0c709a534d182b9ad0c708010ae582f2ceb9209130b8985e443ca616d305899a102ef4709a504ec9ae8acf47097104d29068cd0127ba8b5d1c269414460ac53f5187f2483461eb90a92874643a460c6312675568e2a4a1d22b2d1c26943e0a41a8bcd1d4bd410ed59a385e58ef3ad34709d9297a5268e14420cb50ffa854744d1941a39b8282692fd4709a50f828e9badd47166b05dd85c443cfa0b612351c30f414697aa3840082694185a0a230fff9350c18420ba105a085d043e8208c1051a823d418c61ced0401824f4158a0a993d8a87462a1470c01155482464ce021d690f9d85504195615c10554823eca9c26a60ad91c300412e215710ea0947042a821ef106088322463021e10a691c30b414467923055e832f4988579238400825c43cb215590a9085f84c2475f650f405048e3c36151b0595832ac16762f58bb11c28ec2c761e3b049d82cac3e560cab055582cec3fd60bbb0e8d94f0af8470c210ff05708e3d167ac304165308e1656) (ReplayFast.packedGroup 6 0x67c904ec87b642cee32410b7b52eee3e3252f4b9ddc5694a37608870b9385d3c179e162f0b67998848c760a3904da854dc148a475b127a9fb04199d51bb86168288ced76157d0ebe82df4b1d61deebb5dc26d4100209a506168288c91760cad04ee857743bba1eef05b79fb043d6a1e8b127a8244c3aca1e13225dcb72472920c55345dc7a543d0148bb84d2856949a765a3b06538569ccc42463b051c87f1c148a5d3b04b282e9418ca0b0504429cb342c4e0827209187ca412315d3b927a9fb043d4d4d3b8ad2828b42d0e0b873152998848c76080705229100418d6166b04b58ca7c16560cab0f5582cec2a361fbb12d4518ee134a0a852af6568ee10020c2d281d85454162a17150a9685cbc3a5e7ec10f5a8262c92c615750e89875d43fe60b4b05288af3c2fa9503b84d29eb54120a09650eb282e9418ca0a8505828221468927edb0f9b95b6c3d16098b0b9b8244c3a261eb50f0985d4c3ba61d3304d982e2c2b961ed30659830acef061519061b9348c4c6e0a36bf6dc936ccd1a28db34e5982342f6d56dbbf6085cdacdb7662105e687a2c2b1609130b898784c2ea66970b16dc55c42c4665eb0b5a937ac1562579b0ba282314110e17270ba782f3c2c5e16cf04869fd6cf7361536bfadc56942dd20a45061c8a36c8eb61e4d35ad51d6e134a0b05044297632d6b7080104d29856c90b609130ae596e6c5d320bcd0ac585c4c3d2615530ed885d0414a217a12ec685884124a53f8b0adc200412e20a210fe8877442d625d8d2e2d8244c3c2617530ae587a043de22e9905a082f348912230304c55716e100209710b4985b4c3d1617a105e682d045d32448917cc5216e18021e53244d876c410421d91052885504141e0aa93df055e6ec336419b0f5a87a9af7371e4d248d56e6e12e217530ae587bc45d321f9105e6884543b615d9b840087a2c91360bcd06108d1e4e7f1459b8fc8876c2f3370801051085ac42dea1e8128cdc23043ae9619b8f5a8561a833715a50bda94844d9360905052282e14108a6491256a981d414a21eb529658784c12261e530ed887f44171d6c9bac4d92b5299370b930bc98244c3a261e8b0ee59b86ab1371eb50f269026a913708010b498794cb09617a0a04dc569414720b6f0e97823bcd23615e1248d85cdc51b624db34e58e1a416561eeb183e82c4414d6166b04b58ca7c3e560cab0f5587fac2a361fbb2a805a46e9c36491b9a028784c162609130b8987a2c17966e1b974c82f329c37097104d285cdc51b624db34e58e1a414ee0b2b0f7585dec60fa49cb057b95fac16c25beb05e6821945d3215cb0ee587f2c12261d1305498794c2da60bd305699ec44b9961ef13bf5c5ac4640957eb8b8895284653e2eb73f8656fae12e21e8b04c58244c3a2617530f699ec443de21dd12315537aec6d61eb52e7c87f9acbd708010ad2830b485d615150e8a82c542e2a1687065385d3c3d5e1faf0b9791bac17ce16451aa451bae121a1e4d24b1874bcfd821d750f4585ac4cf2142eb86168288ceed6157d0ebe82df42c5e1def2fb582434b1d708ef3f6087a2c131609130e898b73c3e162eceafb5d73e42a2d6f6b8ad2830e4a985776ba8e5911acc6d6536b35b596daeb9f21616b5b5c5834d04230cf21b554daeb9f20816b1b5dfb2c3bcd436b84008269492c61e4d171b91b843d16098b0ac58762c12261d130b8982a4c3ba61d3304d98582c15161d4b0fa58572c12561ed3065987fcc2a960b4b0f4985bcc5d32746b3d51951ac3db26c6bb4159232c3d01746bb4e082002a8d709a504ec9ea8a88d70ab10bda94844689209b50ad291f2cd0426e211a0299eac148a5f2b0ad385b3c8f5567abaf9587cda8f575bab2f9582e1ab7575f2b0f9b8936c51b6386934e582cac2cee1eeb0bbd8c1f4939616f730d5820b43d16098b04898744c2ea61ed33b15586ae134a0be3174c8572c122616d30f459d8c4f4c566ab8400825c4711a082d0b8987a2c1316088b04898744c2ea61d3304d987fcc2a961519341587a0418420a210b10982ac3b621f912b15582ae134a096505d285962be57080104d28288c3c9a2e3724b1950848dc21e8b04c58244c3a261d330b0582a2c3a9615cb0f69832cc3fe6154b06159b8acd0561e8106108788414424f8b065a89fe48c560abd2ea15b8ae1002522b3b15d492cf855562b8f78855348c57097104d287bc43a4a236ea515c200416826e8aa915c7464919650cb0f405f0ae1002097104d285b64f7ba0b41047087a043de21d251b3a5a0ae10020c2d051187ffc1682604aa015c20042bc20c21058887a04653e0b41046091a8a8f97080106168288c13ba15dd0eee87bbc3c9a2e370f458262c12261d130f098582c3fe608b5061a830848f1569cba0918f56293973ca11b2c9428aa39709b506679bb2a83971f912c905fb2e2b4a164522165bb2e2f6a34490ad282dbcf596337f0ff35eb2e2b4a1d0d341094b2c148a62caa965cd0142e6d62cb946d8561c3d4e5b4aae65c25c4134a1d65174c876c42b961dd1048987bc42da67b10a465c200418424f8aa865c200412e209a505a085d043e827b110f78877443b620965063282a62b69708010600830b4145a0b6f3410825bc49b622591c348c33cd096082d059587a2c3dd60913183e9cb0c3f2a1e21042a87a04135a1d4105b6855043ada4251048d82c6c3e561eab0ead8776ce49717950faa5492e10020971061085f843d021ef105a09ec42e8970801061087f843d021dd12c25c5d043b61684b974c8572c12261e8b0ee65812e2e8208c1051a823d439da3ca8a7c5c2004185a1e2124d159e2e3c421734a3c5c2d043d017b8b8ad287f1c18721fc70f6382634e385638b8ad2873d4191a53f30f2285c1c110e1d270b9385e5c2e9e09cf05e7858bcec16730b26459722c2a6e0c3920855ba2e11821fd4a745c28b4db863da723058246412f61d7b1e0a87cac15561feb0aed946b4103a0ad4ae45c333c3d6a490aa645c5694120a0a4505c285914108a153704c78779c141e34050f0987c4c1226))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15a505168584c8b2e09150f8a82254150e1e87045382a9c18ae0b4f0fa782abc2d5e15af0ed7831bc14de1781042085eb418da6597051c826d48ead50d79dea855c2c1af16530eb98b3a2feaf15a50b728779461e259810ef5888d4b7c147578ad29c55c166e1cdd052298e5ae6af15a50b1185b943bca30f12cc087bac3bd60823061182cac3d5615bb0a7d879f45f0e167cb8abc569429ba6f97048287f94170a164504228763c2fce1e0f352b82834191a7b96b52bc269416aa09db0655859ac17761e7d061e9c15c18ee09d9056287f24977634050b888784c16c25e20b82bc2cf4efe21f2f04869a084680a6ef0b7cbd5e5c2fce779784c6913b2af2f44ed25cb82834f72f1f2f34109b884ce4d4b978646913b2e72f15e1058854e5e13b24bbab1cbcdefcdeda16db04ed82cac19561eeb183e8e202cb2f1eb505975165e2b4a0a2d0b119805c3dba17dd0fee820f43b460ba30b238251c18ce1667066b8773c135e081f0b4f876b4fa2e09050bf282794148a0b850b22821142d6e0a4f0f0b87c3cc42e09a50a6e821f43b761f2b2438855dc13b245b505628d0143c260b1317728244c2e2608653410822cc14e614f30b9982f2c136277a2be8bc5374842e0a0d2a8b826343c2d5517a552821f42b760bbb0fdd82cac19561eab0e9587bac2a36096b310b83234136a79c904f785dbc2aee6e21341097cacbd5a6727235685adac42f1eb50bb75085e954a087d0add82eec3f760b2b065587aac3a561eeb04ed825ac1802307d04da97d22c02f15a50b1185374c74e1d8d0bd187e1c188e0ba70fd382d5c3d9e0caf060f8747c163e1f2305519b39c142e164504c68d124180215a50516826d43e922afb04118889c1676173b059587cac18d608eb0b6d8336c16221671066a87c843d3a080d0aaa52b9e3a5616ab059587aac11764fc0be73c2464fa861e18b673c5694147209b50e8683004134a15a505169b19c2f6a4a6725f09999c2dde463b065b8a36cecce0b0504428213c161e2b1912268badc3c36091b058d859f43cfa0b2b0f9587aac2e3608db0f5d8326c3ab60abb0eed9019c3ada173d04de82a743e5217c50b8c87d54866a0b98bb33c93d4fd821d6eb333c2694191a4467065b82a14af694a678ad282414108a0b0f052885ec4ff4e6e20b633d619c88ce0cb71a029fe9cd04144678ad2829149d155867864685bbcff4e6821371097cac3add40678e9e96fd2ff4f1eb50eb757e9e12e209a504328ba642d9a15cb0fe58244c15261e532ecd82b4ca74f33370ed858e9e2b4a0a2d0b119a89c12fa1f7d047e8568c2e8e08c70eb382d9c3bae0a2f04378547c153e0bad0b919249c136a75270e8b97294b64e1dc305e183234120a1fe5052282e14108a0bef0adb8253c151e1fd105289e29c3b6234971a025e29e134a7209174c99f2413b21ed905bb85fdcee4e1dc30abd832ac7b0177278646918ec17dd672784d282a14680a39b6ad93c79ec12f6157b059587cac19561d2b0f7582aec2cd60bbb2d135d49e2b4a164504c68bfd43cf60b2b0f759e2b2924f0a0d0ee1879ec12f6157b059587cac19561d2b0f7582aec2cd60bbb04da9689eb94a6648b513c200412e2638b23e38320415020891064885a4410ce156704d385834f04d44278f5a85a9af04f16a72c13c7934185a7ec10f458262c12261d13054582e2c3e160bf50efa875d4163a5ec6a3e3c200412e26ec70f808220414c2166104b08291c168e4dc70ec35b71e8b8e0c2ca6e3c30b4130e1e4d0f5a9171efd821e8b04c58244c3a26160b05c587fcc2e6a6f830fea57b1e2d2a09acb763c25c41446464705c687e34108e17a70eab8273c115e0aef2163973e4182d42c78ad282434da8e6347045b82914187209b50ab7820042b4a4d47126d9991c5e9e54a123d087a2c1316158b0ef28244c3a2617130f098582c3fe61e932015928accf1617a0b1a3cd0143c26091326a399e4ada8f754726a3c7ad42add754784d2856945e9e158b0b898554cff821f8f05c29f91c116e0a851cfb5f91e2b4a0c391cfb82694110a1d0f3323c26d4fb19464784b8826942b4a0a23324387914128a154505a287c1c164e0b970ea78573c185e0acf167c9521c147209b5046787ad4b70e57873f608e7dc12ca08853f089f634181d57878ad287f94148a5bb3049b56e1e2b4a43870522824dc680a6ac30f0950e1e100209a506169b3e43d1a7ec10f458262c2b1609130e8985c4c3c2609b3065987fcc680a0937126d8a36cd39638690fdb82cac3dd6177b183e9272cafd6402b0fbb82d842db216590aac82a642c421d1d181f5521eb9f215e6b243c2004185a5007066482b2417f61dc70bcb8235c2bae1d2d04568255cf20e47072e7c8239ace0f1531122451c1e134a15a50fff82434150a0a3904da8595c3d6a6321327985e7417d209d90f6c8225c4c6e0a96bc83dc41c2b49590784b887bc43ba2236eb883c5c5c148a0c3904b88595c136a5cf933318936c11ce0a0d0f468a36c70d269cb0f5a879341656089723709fb043dd6177b04c58c1f43a2657eb24e587b4c16c20a973b188a644b7d55007b16d989ecbff60bcf2db557feee5f64c2d3dc598dacd7f61f470a8b826dc131a6f6ab5fdc2694c3f60ad92b31973e439ce51b504da8936c3d1a28db1c349a72c16560ae70f7585dec2db2307d24e585b9ac3f756632e7c85694102e0be70ff38739ca4220c3904da8936c51b669cb369682b9ae5f7636b29b585834acc63449267d973e43d8d4cfb84da93deae9f708552928826b2c9f70c010ab8981e48bf21e712a21982f416a21f510595855043dd60931050453deee6320be704d29cc643c9a15170ff3977cc3d6a7ec10f8c9326cd04230cf32799258c8dc263210f458262c2b1609130e8985c4c3a6609b30b0582a2c2b961d93042987b4c3fe60b4b0615854645d3226370b7387b64dba20ba506329348ac4f709a50ad282ac4e7760a0d0486978447972172f05c3877bc2d9e5af50542826d412de0a391d2387f94170a08450bc78543cdd66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a1f924687a4a943f09a50524825243f4a166505b287bec4f1a25b1126d859f43cfa3a811e5087cf4187a0c07050385564542a3a9aa00fc26943e8609b524b79cbbc83de5bef0efd87bec12925ed6adf7c2694d35e0c0104d2828b4119209c90ae48571c3f2e0a570bab82b5c17ae1fad0a7392bbc143209490aab87c5c9dde1e56a0f7c588c3c36151b38768746a9ddf09a50542879343d6a46e134109b884680a55b0a577c5ed4ae5d72ef8600828b4f6de2b7f0bfd82f1c17021f810fd6829b4e6ae15710b119e6bce4de6f2f065582eac2cd616bb05dd8e2042e221e7d0b9e827843cc6170937615edbe18027e6f05165adbe2ae21f17050c908c43c36151b0e8d82cac19560aab0f75859ac15d60b110b88859c42e1236a0a4b7db9bcb35e0c0105168adfcfcdf1f15044a913b2dcdf0c010516825042ff60bc705c087eb43a1a14e73cd798112e4df6c6f1c40832ac15b609db0aaa83352d8df686f0595856ac18d608eb0b88879c42ea209e0b437c588c11b61555066a8276c2bb60cab055582eec3af6167d0f3e8208c15c616230bed85dec176a1fa305018558c12c60c2304bd966043e567ec5041d9ab142ea214f4bcd7d5f3c835d59af84d29a6bebdae094928da5c6be144609230a9188322835f15a504da87d24b95e0ad50bca855c42ab61d5b0bad82cac3e560aab0bbd829ac29d6097b05b5902bab95f15710b6d87b6c13b615db059587cac19560aab0bbd875ac2cd60aeb0ebd902be4caa7f2f8b889e4dc3ce16f2f85ad8276c2f2a0ad4ab97c269429ce09490e8685374191a4d2f050c87c5c150a6d2f1a0293754d0416d2fa3909b7529a5f16230f0d8246c2a361d1b059587cac19560aab0bbd831ec17761d7b06118995416061e6304da879f2ac5f09a52f6b829241292722f0a6e83234a369722f860085a34b85e0a410a6e9598ab85f0c0105169e0bc3e2a08950a6e826d4ef2d782fa7d890a0483ae7880a417c3004134a16410f2097b5c12921ec70b469b4e29f9f0b4f055788322af9f7f57197896f843cf60b7b059587aac3dd616eb286b58f3e2c461eeb04f5877ac16561f2b0f558226c2d3614fb0bcc8ddac6fa969cf8ad282f64dd9d71cf84d2821943cca176517728d014f9816ecf96ac878629d9f69d704d25db3ea72e09a4ab67d77dc145966cf96d288064f7717acf859d87cec11760b2b065587aac18d615eb0b559e722b99f1fff38278245c3a1a78cf04d29113c8c0578cf8ad287ffcbe9e084504479213cdc426821135d9ad3abe9f1fff322787adc724a574f8fff9a1c4dc4268213b2794d3ad69f09a50528822142f61534f84d287ffc3ede6e4f044795c8412ca1d6505d283194105a1e8b04c58244c3a2617530f699f3f449fa6cfd0f94875dadc9f09a504429b6caec9f080104d287ffc3ede5f2b2a119258c2bde3a59257394044111e0a510442876c43aea0a21046087a02c89f09a52227c2a14909e68213427cd014ae41484f8fff9a1c2e09f15a5055885914ad6e1f4904d287ffcebee51d70af790fdc2eca0a65394787adc3ffe39252747879c42ce21d910f68976dc876e0b2b0e9585decf76e3d7b04118223c8b6e17030b5a9668c619e171324b185a2c9f6d4e8f847582bac2dd60b2b055587aac16761d1b05bd9f39ae51f09a50fff827643db21d770efb87ffc8fee16b537389668c105a1f6f0b8987a2c13161e4d18679258c2d1609130e8991b842b961ed3388785d74f7720b3b0f9d822ec97720b2b065587aac111e08eb043d879ec2bd616ab0f38859c49c521d910f688593c85ee4fb6b887c30b43ffe54430595874ac3dd60b3b0bbd993ec111e580f2907879c4a56e1d913fdb8593ae41f6fb727db5483e10021ceb0b75832ac3d56166b05bd96c8c10461e810b81831543fe9580f840087ffc3da216710e7585bac19561eab0b3582decb64659090f40828c42c9d47f79ec0832ac13b61f3b0abd9eee4104636fb17fa50fded1ee159d26fb577de3cba1f5d0eb6537decbee3924bafbc7ffc2c1a79f6b2fbc7ffcb3ee79f7a8eb857bab3ef09a50fff873d4f7720b3b0f9d822ec97720b2b065587aac111e08eb0af585aac3e0a1e710b38938a42c9e54f70b5a92cda85ef0a230b818760c2f861d23043182c0aa9ef1fff2cd185c4c12664cb733c05a3de134a1fff3408857bc2c1a4677047582bac2dd645f9059582aac3d56088f059d85dec3a360b7b2c848593c2a0a76b70fff978dc2d6a68212cd19b2dc2e260c5304998222c2d161f8b0b2585d2c3ede1e4d3f6091b843d16098b264d8244c3a265d04a33bc79c42ce21d910f68986dcb3461713044585a2c3f161fff323b82cac3ede1e4d2a21591de3ffe1d2b295b8593c185a1fff0fb787934c9f6088f3fdbd3edca4a26fb785c1826b29f6f0c2d0fff87dbc3c9a74fb0ffa5eede18021d7b317082aac17821d1b32db85502876f1e1b0f3d9f39abb6f0c01059d881a416560aa13e90596de15421e18a2dbcabecea4e08231b7d8776c3d560b1b3e73586de2d6a0c01197d97f5c1656533737eb5dadef9ce1eb6ab5bc569415b20c1528eb87ffc2bde5737215b9180aa56f1d2b0f75938a2856f15a50fff99cdcd96f1fff265bdadac3edd74b78fe4938a417d217a90b275e2de134a1fff1d278abec7bfa32fb2c848208c2c9e50810b81878942f5215f8ab9bc5ad4f66d6737a5dd85f643aed7b37af1b879c42ce24b3786009c8dca66f09810f90824c42ae259370595831ac2ad65fd7048892ee4f26f17090b68564de2ae21eeb059d82824f77217091164881fc12215e37847582bac2dd60b2b055587aac167615db05bd9eee4f03a7526b91bc30042ae26fd70595831ac11d61e710b3897f5c2e761f3b045d87cac19561eab0fb5857ac2d561541271482704f3ad5fd7bddc8e5eadfaf0c010ab8874ac2ed61eeb059d85dec2a827bb93a939e2b44382590904118dbec13b615db065582aac2cd60aeb0b389e75e19620b8904885a75ed7460ac50fe48d8f2a3af62f93ddc9075e16763139124457b5e1802) (ReplayFast.packedGroup 6 0x38dd0f61820b43d16098b04898744de701bc4184d2a81047baa41d74c2082ddc2b6e0ac50a86877f471ba15c30416856742b1634fd0b8985f249a0198418fffb81043d6e164f20b887cc469fa1e194820ca654626de04184dab2603408315a50622876143c6dff818a869967b7f0308010600825c42c121ee10f788d7942bc21de10f0887a0418d61d41126a71e063da23c34c3c0c93944099fb818f5a829db77031eb505c776e063d6a08cecdc0c26942d0a1f050b4772e06bdae099ec5c0c5435a701f3818ae5830ac89bdd3818fff87dbc641a38dd11479ff7c1385fd818ad287d242ce208eb0e7582cac195665c8c6c0c23ac39d60b2b065582cec2ef60bbb17408f8047501f9819026833543caa2328ccc0d075d83022e8134d4726062b4a1f492c28b0603630315a50fa4826d4b0a27f5d60c0cae5483ae2e811f9c6fa06136aae80ef40d7b5c158d9e818bda9733bdd03735f04b76ba062b4a216f0fa4896c56d03fc81177e75a063d8a1d22cb40c30042ae215a50fa4879c42e2209c10b848fefb35035ed70fcf7aa06131a8a816540d9b3cb99d8a818ad285854643e08fb0a7d832ac3d5608ab0ef5938a3f9037acf17406f206197278110ae1672062b4a083730d2bd2042c8a61b4fa40c5374803db481ca40826d57e01948184d2856942bc617e30432879943aca1765041b8bb9429bac081200f85914170a08450a738765ce39e0996e040c263429ce340532c06fc06134a15a57f0087b9417ca08150b0a986942c263e0104098284c4f7a16850bbd87dec16561f2b0ab5823ac2b36087b0bcd859ed32020c2d4a808539ce27e170304028765c190616832aff90ffcaefe09ad057e896fc2b86308d1a0265407a202155705a187934100a1d970f419757c95fd990184d2827643db20c970b4b8c4fc177a3a3ee880c55c502021d03043c82a34fe5d810184468cbc3fc0309a5670085a14150a083765008539b9c0315a56900820dd940214e70a6e96b7c803e0b8504228765c132e1e570f5a9bbc468fa3404e500c56942c8a14dd04c69007ba40315a50511965fc39ca09e52b7f8788c10c65c3f66008539c3f0a603ee600c269510021ed90b4b910241656159b0f2b87ad4dc427fdf1b3f8d1f4132e1cfd1a028800c2cf188018ad2957fc87fe47ff1a028784c162609130b898332c179615c322b89fd7c132e09850ecb51ffe2b4a0c2d3204896fc132e09ad04c285a0c3b2d43ff85c58312c12260a9306498d01454dd55ff9147876741716178b06258244c3a260a930f298232c1926340521b882ec4108615d1299f55bfe144672ff2eaf9d0fc3a461d4d257fd37543f9972ffb3bf8539cdb7e228f373f85694185a0a2332048cb7c132e09ad04c28765c190659b1168f8748c2b8615cb0f768244c2fd21e530e7c82ec2aeff44912abf59dfe2b4a0a230fc287614132e1d9706418748c2b960bcb048985c4c19961f8b11478f07aaaff0c2d36df8d014451e7e7eacbfdf0fc29ce713f0b81956fcdb7e228f2b3f5f9fe65be25bf04d65b9fe680a1e570f5a8d1f2acff0a23341f9befcb0fe09130f2987a2c179a17633e788748c3b960bcb0e8985c4c11960b131a028cb7c45fe0842ac3fc288c3c2615cb1a028748cc8120c8304cb922fc3b2d6fbfa3df8244c3c26353f1a02896fa8f7f0a230b1987a2c19960bcd0bb18748c1796171305898d014d8216dbf8fc585c4c11a65a3eaadfc288c3c460c2d3d9f8244c3c26175305c587d2c2b963405114799024ee620997295f8570c3d9659b104498765c10861533245f8b0baa57f09710616873f415fa7f5f04d68765c2e3a48bf21388dcacae7e0bb11f0c82f32917f09a50ad2827643db20c970b4b85f14114a525531e78c1f2ae7f42711cde9acfc2f617b3f8f459375410596b3f8b1287644827e0804a99fc25c4451e1d9d0bc587e2c18961d130b8982a4c119608d306498210c3de23405117f5c4fe987e171304699f8fa827f3d3f053c5f8feb47e228f04e18332c1396091305498784c16a6423ead1fc2e2c1896091305498794c1926423f9a028edd2f87f503f2e1fd757ce87e73dea61fc7e2ccabd743f8ae582f2c12261713066587e2c8abd683f851187934c6be328aa81fc5c0ccfbd603f84cb8795cffbf1eb51b3f820b47b625520bbefc5c4c3bfa3e7eb3efd4f7c2dfa3e7f0b898562c179673dfa6ea8e852a7bf66df0aab82a342b4a0a2334ef8f9fc2e260bcb0e918320c3b2e1f49266f5a77e2b4a08c304fe8d4fc12261f4906659337c3b2e16832fc88caacb8bd66df85118220cf2be1d22ad6fc2634191a14e70aab94b7ef736463ab16fc30b414460a83044189aaad9bf1d97266fc7cc4140a32d50b385937e2d2a1574a26fc2694185a0a2322b885a0c190609ad0e9187b148de17f5f86169dd7c14456f5f8fff92e7c2a8d775f8b418320ca6e1675f9c6e8d9fc105a09c30f4588524b6e1735f85468cbec70cd635f844182534179a5d5f8f458562c1226171305c59957e2d96455f91478270af2bf15cb05e58244c2e260ccb0fc59717c451e299ebf2fc200412e209a50f808220414c216610f30825842c021d0139cf92e7c2fc6745f212fc7ad4130d7c5f85419717e185a1f8b23888f9fae8bf5b9f0ffd8261cd43e6e210bd08a36cff3e1efb05468761c3c9a6dc6bfcfdad3c105a1e0704c58badc3a261e7d0ff9830f418695b9f84d285a14cb3d4b9faf6b8331ae73f09a5200f87d7c198e1d7f0bf191a7c2d0a09870f5a9967e641a082d11478562c4a6a70d0a4cfc7934641a1fcd114787a2c2b1609130b898572c2d963e7f2db88270a8d3f0a2d0ffd9287c893e77d1146d8e1a4d3960b2b0f758c3c44f1a262d2d6e859f4153a4e70a24fc26943df61e85126d8261c51b638690f5a9a72c16560b5f371085c6c17b617db058c87b543cbe1d5f350f85e84176217b1042f87b7c13be1ddf05ef85f7c3fbe0c3f049f85cfc117e0abf0adf87efc2cfe6e1f0eda85d7c105a087516a45b87e7ab620d90b3e8761c176a1f3d0baf87bd45b91))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6e1202862c4703c20c010ad287d24136a25b113c696144475a3ca15dc0820b43c9a3869146d9a084131646e105958e4dc3a261eeb0a8d8746c3da60cab0555b24442cd60aeb35f287ec3922308010600825c42ae20b510fa8828242a820c8904109848bfc231fff0ecf87adc111e164f230187ad42b4a0c2d19069a08471ba83611c46820b42e261e8b04c587a4c2a16088b04898744c2ea6092b0f69830ace8d61f49042f87b7c13be1ddf05ef85f7c3fbe0c3f0f1f874fc3e7e0cbf0f5fbc045b022159d04ae8c574135a09fd6fb082b0bb0230c010f0c8246587c2176905548a003e02308010600855c43c361d1b059582aac3a561eeb0b8d82a6c15d6e7e10b049470414121e810a98820844b4630aef3f0c25c42ae215a50fff87bc419120a0905a887ec43da20b313fd28d7957f021df70af082c642ad25620e1f0d6074145983e18fffa97843b3e15ef0f5b8223c2c9e1f3105468f755f542299520b8b56849021a5e18ad2bc78417de15b704a787cc415ba0a8d061c8f754532a3b9ef8f0d180d23c2cae0e8f0c27f4c9bd91e1856eb5b842a1e178f40f0c91351b4221250f0d8546c16560cab0f7582eec61e2b6e184da8a2b3adc30a8d1eeabea8469fa1e195f908c3c42bd60cab04558e4dc626e080ee570e56843e6d8ae1f9d0b4b843c1a32f8e970c7ffd1cc2f7610af787ad5254215a50f9b830e415ba15a5061687ffc136a24db0fa4896c44f1a58511e5085bdd4342320d1c6e820b4c9e649632a119c3443d163a590489963442b96092b0fceb038798423b7cc070c2a0dbec209acdfb0d8bc41859df6185118220cb6e246f10e9173d87f74220c963d07dd863d6ae760dbb0ca9fc12324671209179d86144692a141b0b0d8471ba388d041685c4c3d16168b0b258244c1726160b5c3087b0c11060a8366b070d87aac209a4c1b0c572c3f960913054987a2c15a620c9041673586134a0a230e91aa585aac31e490b32883242ea608d3048985c4c3d160ccb041587e2d3f41a9618400830b4641a38dd1c46820b4e1a209ad0b898262c2eda08ed06298222c3a2608f50ff9830acac618e61840082694185a0a2305f7a5e843d6ae86119068e374711a082d0b8987a2c13160c53044585a2c2c9609130e8982e4c2c1615cb0ff9830ace1a284612db88220c1506afa10e91826b43d8a0a630ee2823b4146a7a31047a6118614461ec35c30c5bf43a46094d28687a186134a1e490b32883242ea608d305698244c2e260a930f458332c10561f8b0fe5a7e875f4257910ae66be86185a0a230f618570c2c3a0883262165e87f74220c90f5ab1e86641a228f33af7ee8611a60ad30b8982a4c3f163e7f261f87f2cb6e1f3a18fff873d42a1a95a10ecf85694b94a1f495ed07f6863e621670ded0c2a34136a83c15ee08ee35a54215b6c6d0c28b45552481d048c75686107215a4cad0c2a358b41e5a184698ffbc8821c5a19eea8ae55f54215a50fa49da950782a8c172507268611a60ad30b8982a4c7cfe4c3f0fe5bfc83434309a50616879244192175304698244c2e26170b0f458332c2a161f8b7de08e9642b861ec32c6889a6b0d434a2b0f407ea863e762fe920eb76a86136a2ceecd50c5434134a09b57cc082b742d6eb2a18b42b4a863d6a92a18511bfe0441921753046982b4c12261713054987a2c7cfe4c3f2e2f87f2c2b9a16fd0bb18d463c94315a50fffbe28501421fcefc50c56943ffee8a140508567bd14315a50fffac2850142161ef850c3084cf15b0a18ad287ffd414280a1044f682862b4af7214050c28e5c081ff2191ae9717b7e433a9f4790824643c32080f0f98a41031e43df411c9b7dc862b4a1fff0aa38799c3dae0baf7c1082b64142a0ae50af29180c107215d90bec877dc3aee932128eb82e7b264309a50bf185a1562421d3905628543412e209a5051187ffd03821dfd1f3f85c4c11a60af305e59fa8c83460b250e928593c3a461ef10f988218c2c12167118d891ec362431fff0447a230411d60b2b05cd82004185a1fff0a86bb08441921753046982b4c122617130549858cc16261f8b1b1f8f9fc987e1fcb1147873f42e067f5f0b2787cc42c0a0ba905f485f2418521f410f3c826b43d020b51060e820846cddec21a427bfe0358431fff0fb773086134a0c2d0511827f42dfa09ad0e918d4fc197a0b2515d57e086134a1fff601085ba531820b9f0bf1a61042e0ae0210447b7d057e81e021dae0854350381c0218fff87adde58209a50bf185a142a1a09a56de0879244192175304698244c2e261e8b1f3f9213df78316fd3e7885733b783cbc16fa087ffdc1821f6ee5e0c7ffc111e9b417ae0af7042e22fd810f7085b85218183c186358afa4a671bdc18e958a654165617310e98831ac11d69680fae0c5ad51701b5c18ad287ffc107298c105cfa6d0482e234fd34e789f5411521d2b0b958a65416561f2b0b98874c418d61fab1fdf87b84ee0181c184d287ffc2c921f650fd285594419217530fa98234c15a609130e8985c4c15260ccb0415875cc3f161fcb65609180da5821eb6e560c7ffc8822f2c185cf8c87ca3add2c18600830b4145a1fff0b74a6304173e2f5f0ace8d3f43c320ba94c2087dbc89be15f90f619835c3da215fd04108a654135a1541060e890933183321f2b679a0435183177b189c8be2311831e710b3882d443ea290c18b989ba93c1831fff5ba085ad57e82659f0f5b6fd0682e24810efa0c74ac532a0b2b0b98874c411d624490f386dd06145a1fff6da087adc82e20ad5066a8d3f42caa3598eda0c7ad5ff019b418fffba90429de1f6f45a0c25c4134a15a50511826d5c08258510e72831143b0a0a7705c785cdc158a09d90fe4854343bfa3e7f0b898234c2e660ab305798562c17967ea320d18dabc2a4a0af70e8c87bc43a460a990b048218c16c2352f150d7050610023c1f168f8332c159616cb05f48244c3a2617130b108784c3a6617b30ae5832cc2ce60af30f4085d049d9dda418efe8f90c1059ea418f5abfe0578828a418a86877f4619e) (ReplayFast.packedGroup 6 0xbdf18600856942c463869146d82cac2a8269cb0f7587aec2ef61d410f548c1f41232091b0a8d87cac19560c5b0b358796c177617110b3e879f479420ae10ede87b8c3c2a37ff040087ad4d43e6e212b9099784839617a0fb78c55c4134a15a506168588c2e8a08c50ef3825243d6a320d1c6e9c344135a161d0f61873f43bfa0a0f0bc2ae3c3c5e3157104d285694185a162305f282055b1e208c50ef3825243d6a320d1c6e9c344135a161d0f61873f43bfa0a0f5c78c5aa465f9d8f18600856943dca0be5040a858547c02271f13de823ec45fa0b1106558570419423c18dfb8c26942b3a0add116a8f80c12921eb57bb8ce374e1a1b7718600855c4134a15a50616828b5e66281710f488564416ce1ec70fe3825243d0a1eb504169a87c92c6542337108c83471ba1e8b04c58e96412261d130ba985ecc2b96092b0f69859cc185617b559189cb8c165670d168f0b2d44167609ad0b13830742c3a17850eb687b0c2d521cfd048c8c00c14f181718bda82004134a0c2d0511be9c56ce21ce71f018252514e1b671d91882cac3a561eeb050d82cec2ef6b870fd38c2004134a0c2d05118745c12921e854538c7ad4105a49632a118c83471ba57210f458e964e1a2091368f08294c2b9609ad0b0e82875e8e31ec30b7e974843a462e8b0ea685494b7360a210f186e1c730e29dd14438661c6134a09050f428779d09618871860085694145a8eb10ff2820542b0a17855758a8ec41302bbb10faa82e543b821fc10eb685c442cd6096b065587aac2a361fbb0b0c85a742cf9bbb18600828b413b61ddb065587aac2cd60bbb058d85c44794263110b3e68ec61802154162d887d543db609db0eed87cac19561eab0ff5859ac17760b1b3ce482c44fa22249ee2d8c28b5c3621d6d0bca823a43ab61f5b0f9587aac14d6091b060d9e7243b521618f0d8c28b4103a1ded124f8ca7c17760b1106558546c6d3daeb184c7a5f44141d8eb18ab8830b4145a1623425885d14118a1de70f5a820b4d43e49632a1195c84641a6e211c6e87a2c13163a5938688244c3a26d1e10ba985ecc2b96092b0f69859cc185609ad65a8830742c3a0a0f0eb687b0c2d521cfd197e612c61802307d1f00a02c561621f550ee087f042e227721048c6c2c613b61ddb065587aac17760b1b1a74602c6180215414b9887d5413b61ddb065587aac2cd60b1b058882284555197318516aecc42f2a1d6d0ead8fb9484a1bb318600828b43bda081d194f8d67c11420b10f998c3004134a15a50616828b414461fff0fd382c7c142e0cb704a487a143d6a082d350f993cc92c6542337108c83471ba1e8b04c58e96412261d13052985d4c2f6615cb049587b4c2ce60c2b0bdaac8c4ae4270d168f082cad96a21f9d0e9582cec161e0c1d0b0e828742f0a1d6d0f61b28c42dfa15412e908748c10422e8b0ea68549554631e312dcd728c6172a1ea91b6a87d5364630c010516831ac3c3616db0add87d55d86209190fe0820754861ec31860085694145a1fe5040a85c443cfa1dc10ef6a90c62ab616db3925610c68922a4d11a028edd44c861e5304a98244c3a26090b05c587c2c74b2228f68f08270c2b8616fd1a9f6ff462b4a1f4973e882414188a1f854ee8b4a856fa3a0410b1ba5f463d6a8a40f3e8c30042ae2f3d10b2087a4413220bf10bf882d9c3b0215f15a2887ec3e7a309a54f6887d5c163e16ef0546b77442aca168566e8832dbbba3edd14ee8c7ad54341edd1e6e8b4a84196dcdd1860085694145a0add11d6a0b4464120cd5056a85954152a1eb524b19508c3ada3a590bf682e54103a1ded0eba855d42a8230fd14d1876443bfa0be50f3c82c3b3da3157104d2828b42c46c4d15fc885d14118a1e2f0b6782a3559a21537056e88eb47d9a170541688335415aa16550f5a875b543428a410bf68207465fa0a0ec168c5b6c13b60b2b0655874add9a3166b1dc66b347654209a4e668c2e2c10960913044985c2c3a16e4d19d2c82dd349a3c9a1051171346180209a50516827242b921dc905e48215c2fae0b810fd6829b42aae0a8d4ba887c5c2d0ab48110648234c15a61713054987e2c987e3e7f0fe585c0cfebe6cdecba8c5ba415ba6b6ed3a8c31157f21c7518f61b30842dfa1d232e90875342e4a7c23065a72d4612e209a506168288c9ee21ef126788270c3d86bf610f7e826b43a460a1d0b928aeab5aa30c010ab887ffc18820a410ab0875843fe2080904a38751c118e158105c398a94134a0c2d04da8f47d54a209fb04a487a144f720c6b04b582cac3d560b3b0bbd87eec5d023ca10b0387ad4105a49632a118c83471ba70d10f458e964b1a2091304d68572c1256c0e0d528c28b4151a73e50635829ac2cd6096b059587cac19561eab059d8756c13b61fbb174082b543cfa35397a28c77b42f29b4518a75873ad1b021f2b0655876ac2cd67cc4fc28c28b412321e190b5488f53d0a315a50ec2bf68390a37acf17409d9cbe0a30c01059d822ec16561eab0f0d85aac3c326683048c6fe463ffe0ab171c88327daf2209ef255282a34572a9aa0ebc8c78343d6a15a569c885adc18720add0ad287d24136a3acef5c8c5a4c3d2609130b8985d4c4192388ce9c8c26942d0acf60f1c8c269515c2156505d2831942d0a0c850b82ab643db2380e106166b6462a1a83e17f089180c180215716948856dc2c6e1e3760c88ba0416761f3b045d82cac19561eab0635823ac2bd616ab1878938a43aaa2d5ce0c8c56943e9209b52c2896ea44f1a56db0b3e830dc3d6a1e8b04c587cf506c209130e89830ad752216fd19df6ea4614461d23044197483d5231e1b0e8d82cac15560b3b0575adb83a5230c010ad2828b42c4697110fbe853f4175a086d0b918328c129e0a8f056e87d24136a278d40488786c1236151b0e8d82cac3e560cab0555874ac3dd61d9b055d859ac15d65a27058885c4417ca22c1169b60246773e2aa9048c874ac2e5615690f9482cac3e56430104dd876f418f997118ad282b751622080f0fa4826d44f1a585111d68a36c424a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ad0460825443ffa1f74e2b4c876c606e3502fcb4c7c6590a215190b7382af4719da96986169698cc3820ae70a8c826b590a216e7065e8e33b82d3157104d2856943ffe0bf104b38569c2c265ed72417825242c8a1ec6eb34c55c42b4a1fff453482fc42fe2166704b387d9c2b4e1fc70b0982914905d8a698ad287ffd8d52b469042b87d5c2dae09d70beb8555c106e61a50f8b8539c39ba0c39261685a34803db4698fffac1a43b3e1d47041785ebc3c3e0c9f05cf857bc122e4c2d5434c5a358b41c8698ad2858555182321ed834c5695a3529fa92f6ba6a05bd02099f0f3785fbc2a5eada8cfd4c55c42b4a162305249180d175217450fa28221c3e9e17cf0f17854bc3bce16cf0a9b930b42c261cdd0b469270b175315a541d4876bc14de1e6f0f97930b42c26562ec1d4f6a842b4a8da90fcf85fbc158eada98edba7b24162d8da98ad2930b42c26a5a90adb958bc3e6da5a985168588c39baf1a90fbe823f4118e0bef0e8b82f0c2d1a3094f8d4d007c191a536ae8d4c5694188e16af050f82c7c3e3e16ef050b832dc148a5ed70e6e8584c2d1a0c39052492b9c464a76c30655bb3438d5309a50fff82ac41292caa90fab8787d55535ed70f8f72aa68c06d2a8c554c5694bdae0c390edb74aa62b4a1fff5e14aeca43b3e1d47041785ebc193e0b9f0af787adc148a1d0d0f5a9a084e3060c8d0fff95d3c643e177b047d88bf416560cab0f0d822ac3e761e1924088c4dc111e7e6104d287ffc2ef608fb117e82cac195617c90f0d822ac3e761e1933809a73c626e1df70ebb8593c2db20ac50f12996f3765315a54d4097b5dbd02099f0f37854bc3b6ea9290482856142f0a154f0b479ce445fb2080104b882694dde26e213410820b4d43e1e8b04c58244c3a2617530f6993dc43de215d10492876c478ea31fed494dce445fb26e213410820b492c654230f458262c74b209130e8985d4c3da609a538c1826d449b6b2290b47bc8a42eee86290ffb9d8ac2db26582c314fe1443c36151b0595832ac3a56177b05dd919c47941f2298f94add836453080104d282214d69e0a510ed8875d4144268bade14c30042b4a0a2d0fff827242b9208570b6b8275c2fae1fad0aab820dcc34a1f17052292bbb70531f430a86b20a33053a7510ad27a0a611f62af12338720a63ffead5177648767c12ce09d7041785ebc3c3e0c9f0af7adf252f91dfc98b6d8776c16561eab0e9582cec1636bf40dbe4c24157f224970cbe4c26942b4a1fff76e482524419209177f64afe443f0a1eb772d08223b1793d2a10f5b7cf26180216db04ed8776c16560cab0f55874ac3dd6166b058d8c1f44359edc9840082694185a0a230fff87ad4105a49632a119b884641a38dd341087a2c74b20913052985d4c2b9670d14950b47843d6e09ad7f6485874143af4711dba7fb262b4a1fff048ba7b26188a95a0f764c5694145a1623051ca4d242cda1e6d0bee87f743b460ba30b33876b413deeac90bdabcb23d59309a5048287a157f221e16f964e6d24136ac4c947a4b0b25059216b6e164d885d254182c9860082b74409ab2310edd87eec16561f2b0f5587bac3ab6096b183e85e543b821710e264c5694185a1eb524b19508c641a38dd49509c34474b216b70ace96344409a09ad0add82eec2c3a0b2b065587b0c3a56151b0efeb44243e1d8f49d3a48785d086216b7056ea1e043ea9a7498ad2afe44151a08150baa8939414f99b4984d285694129220c90f0ba93457f220c450b5b64d26180209a50ad2828b500921f15044a82a9c3e9e16af0f97b1924149209490ab2883242fce17530fa98234c15a609130e8985c4c1526170b0665875cc3f66150b0fc587f2c74b2a4d168f082cdc44fa0c45772485674136aae48f724cad741445ae49861685874123a1ec36a24877f43da21f310b1c9c6138c9309b54d248269415bab2a1059b66926134a15a50f5a820b492c6542319068e3743d163a590489b47842c1615cb113eb9124120a1e850b8285f9c3b1e1f490f98b5126151a2e390faa79126185a0a23386887874143a161d0f6187d542dfa16db04ed8748c16560cab0ea687bac2cd60cb5183e9ce5b00930c0104d2830b4145a0a2304daaff4559a2b68904e485724178e08570fab85f5c17021fad0aab87c5c29ce0add04a487a142c321e1b048d8546c16360b2b0f95832ac3d561eeb0bbd8756c2cd60bbb0eed8c1f47c020b110b3e857843e7ade890b8685e543eaa1f950f5a820b492c6542319068e374e1a21e8b1d2c96344122609ad0b058572c2c3a0cb50f61875347ab9de89856a82a543d6a082d04c58744c3fe66ea2db44c2004134a0c2d0511afdc56ee21f957d38ab225851280890f63825243d0a1eb504169258ca84672e319068e3753111c289840082694185a0a230e738f80c1292e488d644c2004134a0c2d05118285c12921e857244c7ad4105a49632a118c83471ba57214c44c7a2c74b270d10489b47841726160b0ae5824ac135a0a1d0b0eb1d43011309a55d84824142aca0c650f42832142e0a08170b2a87ad4105a1e8b04c58244c3a2615cb061588b33761309a50ad2b18241676173b0f9d822ec16561f2b065587aac18d617eb0f0d856ec2c3615eb0b55a44243bce09490f5a820b4d43e572137108c83471ba1e8b04c58244c3a2617530bd98572c12561ed30b39830ad96a20a0f6884c5e14428d9109860085694145ad8f1126d9eb3c60fa167d0f3e85e142b0a0b110b8882a7419427d110ae0858642eb20ae8e304c26942b4afc090b678205db1e209490f5a9258ca84638dd38688e964b1a297f10ff2b082660fa2be91c347f026134a15a50616828b414461e550b2a875b416dae2f17b78b3fc43d6aa1a104169a87c641a38dd386887a2c1316746b04d685874143a09130e8987b0c2b960c2b0efe85bf4721a1d232e9085e143b4a1525116673fc6134a15a504a4af7c43fca97f186168288c3d6a082d2b908c83471ba6821386887a2c131609ad04898744c2c3a0a1d0b058572c3fe61ec3201585bf4ea41) (ReplayFast.packedGroup 6 0x1edf059587cac195609df0e9d829ec2a760c7b05dd8777c119a164d05ef8237c2fbe1fdf061f878fc167e08bf055f826fc2f7e0a7f04bf85dfdb97214ff0f268537bb9730a2d0b7f87bfc13fe1cdf0aff8330c3bfe0bff0bff82b7c2dbe3d0d05a18327418f9b8b984d287a1473eee9397bb86a2e610020971056ea82e57fd2166104b0a0b643b0da0b984d28e374641a8639419c8241418ca1e85064285c144c1a1efb04f3820b506c2098b0e8987fcc18560c2d04dab6044459a1e1b0a8d8307416560cab04d6874ac3dd6169523388c1f4dd45833984d2b04e4d0426e210416a0d84b3461e8b04c585c4c12261d130b458592c172617530b05830adeee2e7612ad8ba4e63c9a40d10b7eabe84677e1da50ee299aace8965906d09cc21d43be9c1398400825c414c2166104b0830b5eee2082d0f458262c12261d130b0587fcc3faa1695446c826b30c7315a50622a60a42b4a09b50fa496144fcbdca398400825c4134a1f11044883244152216910e938229c174e0c670eb382b75c87209050f42832142e0a16c76b709609c134de4398ad2adf64134e6e210ed885b1c188a0a8d1a7e8f7542f922aa905d4bddc4105a1e8b04c58562c12261d130b89855cc2ce61f0b0b6582dd4b46208c304fcb5b836fb338dd1906830b4e1a2082d0f458262c12261d1305458572c3e160b7568f096dc4135a1e1d0bfa74f673bb2e2d96eec87c443a4e08a705d38319debb1ddd9e9c8ae0a33bb31fc70b5b832dc2a6e0b377aecc2695c5b2b2d91c6eb2764120a0ba5063287a142d0a0c850b828e0f42f8ead90e4ecf2b65e5b2080134109b884b346082d41b0b4e442e261e8b04c58739c1116168b0b258244c3a260b930ba98582c3a961ff30aa5830acab6270d10f26903442dfa33bf33559b1ab95b30ab17bb0bcb66933e17c6d96cc26957fd2c2d90be378b66134a1ffb616cc5a15ff0182d984d285694185a0c39056e820b43d16098b04898744c2c16090b05c587c2c74b2d1e104d6a2365eee209050f42832142e0ad6e10f7d62366185a0a1d0f0e87cd3a1b31f970fe797b5c125da0d9860087ffc1882de810ea36fd6654fe69cf0f0d8c4548245af5984d2830b414461fff74ccbf66516b209dd0aee87774113e1eef420c85f8c3c1a1eb504008d1f489758b5984d2a95642bc617e341ac97b5dd8327ac30bf760d662b4a1fff0acf8767c193e15ef05cf8ba653d0216450ae5828350cb209132e11695662b4a1fff792c8567c3b3e0c9f0af7a6964173e1645432cbc566185a1fff04c6b2a04643e7d790bbd8223c1656160d04758e234641a16717540879c492c617130f688593c3b2252510b459c83b0cb316b512d88c87c131aca80cd2cc7ffc3e86b7c94c14878351791f2598ad2828b42c46d4590bee87f74107a169f0ed6b2e043e8698295fc88205413ca1f852438826d44f45d459cfccbb06535025ed70bf79ce442c1aa31904d285694d042632104daafa04b0a209050ec2946958032154f0ffb9adac3c4a1ed90bd4971a33f331f430ad2bce652f3298295fc8824143f0ab7d0cbccc30b41446157d0ebe824b42e5a1def0f5a878343c9a1fcd0ac585c4c4eb1f3998b74a8e643bde1e0d13b1970434733b8290f0687ad5a721fd9984b88269414461fff05c685e342c3e0aef674c878342fc60bcd0f458262c12261d13054587c2db3333c4d68f08a10bd333097104d28288c3ffe1cf54d4c82e343fde081f0b0f8247c2a3ece990bf1aba64116eee998546ab0635d330a8d474c73a66bdae171ec74cc26943e8616850ad2826d49a8e99810be687e146caa158b3bef8743b353309a506168288c3ffec219624c87b742bba0bdd044f82a7c2bee84190bf182a3558320ab70f6c826d51b02e8510f5a8313c2a1a38cf04168f6c41365c4998ad287ffdc132159f0ecf8327d7fd20b9f0b468591558329e810f5b8578dfdd1e09984d28288df23215e30ef182f8c2fc608650f32875942eca5ed7760c87fdd35022ee504cf8748c2b961dcb0be587f2c12261d13044982a4c2da617f30ad987ccc15a61519618ca8c66404abe80e18cc2004136a7acf1740a3604151a386739c8ba144a34a154f3c9185ea443020cbd0a9a82f850d42240cfc8cc2694151af61904be85a7c17eeec19560c826dc3db209a50ad2826d51b029981742887e143c9e1eb50647854343c4a17a92ff1820b3ec3309a50ad2affa514d25ed70ffba6a043db2099f67f487614a34a154f0f1285ea4e7225fe30be69c04c122614f334099068b84331fff660cbe06412fa169f6a0c8567bd8335ed70bcf6b067283215a4e60cc7ffc3dba089f054fb5066151ae418ca0cc31158b41e4198ad2b1684102ac018c20cd7b5c3d3df8198ad287ffd7fd2b0190ecf8327c173e168d0b22a3ba360335ed74d408267d003215e357f470066136ac850c00cc56953fd28a68dff4c26942fc6b828cff4f3fa4102aafe9a05eb21439fd309a543f482c5c7e6a094936ba8d014e7222fd9341061fa6156295a0fdf4c55c4134a15a50b1187ffd82d2f5e90ba287d143e9e082f0f178584cbdae0a4904a48779c2c8a0a394ef4c78542cb60b2b059d9e204c6d5f5e984d285694145a16235974bfba42c265ed704a4b47a412da1f7d047e8231c17de1d170b468c2542f85d1e98ad2a07a43e5e0a390a6ebc6a303d334492b177fba63ffe1d9f0ea385ebc2bdeeae954348245b1dd315a54f4085854643e177b047d853ec16560cab0f55823ac11561deb2ec07aba6134a094905429213cab264b80d974c26942b4a1fff048285f943fca08150b2282e15a9d21d9f0ea385ebc2bde091704a4832353d01d4e984008269414465ed70f24825243f4a166505b288324d76209e70e8b827ec2fce17530fa98234c19a60ad304898744c2e260893054985a4c2c6608b3053985c2c105615b30f05854ac1626150b0fc587ccc3f963a5904da87ad552d21d233e78be5a415ce1fc962b4a4da7bad234550e8c87d84681a1e8105eabc283bad30801061682af46a822bab06108560c1742)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb925678285454162a17150a8087f5476c61d74dc92c30b41446157d0ebe824b42e5a2758c492c56943ffe1e450f8382c9c3f2e0b4f0f678773c3f9e0a2f049b8303c3d1ed6850af373896bdae166ec712c7ffc11921ed72f6b87f5b2c4b0801061687ffc2d0208c9066482b242d9215fb05fd8771c2f2e0c5705ab8335c3dae1dd7048082c043a5a08ad59a28255c134a15a5041687a2c1316158b0ec58244c3a261713054982e4c14a6175304d9855cc13e6160b048587d2c2b96092b0ec9832cc2ee61ff30f858552c3d26164b0b798e965cf8a09050f4285a14190a1705047385c5c187231196b7079f166892cdc50473856941742d3c50b8b831143ffe1f9d188c97e442b861dfd6b7074f16134a15a50ef485fa4e6421ed90ace8225c3e920a973b39826d4b0a1cdc584b8826941446d9c50f1185bf43d862ecf042187bc4124a15d1057c7671614461d2304b88269414460a550ea6ad31414ca1da553628320c16c60cb5059a879659e8a1fe105d8876c43ae217a1052882f1417d208c34662855d34d8b09710fff8270c3d8616f915d587e743bfa1de97962875c55461f2c584b887bc4178adcc50ed888dbc12ea15350fea832647291dcc584b885ac415121d750b9aa33163baa15d50f4c6d316134a15a54c6287b0dee8a1dfd0f4b826142b2e15250b7c66316134a0a230fff8320c3ec60b630472832d59e8a0bb10ed885e843f2209d90af4824f429c215c304ba828d39e8b09710544878c3ee8b09c30f61856743bfa1e9704d287535e68a09b55342aad142a4a2e8b55186ad16134a08e50b7cb9a13e68b1fff0fce6cd16134a15a505118588c105a836175c89668c3d16098b0ec585c4c12261d130549879cc16e6088b0b458592c1726175304d98582c3b261ed3065987fcc2a960c2b0b79a0614689291850aceaa6142b2e85850f4b826155b0a08e776c2ab115b0221e1b0a8d82cac19561d2b0f7585dec3cb64671183e87935448a1d2350228758c110617a50fd18fc0c104a0abd0f0a82294152da2458ad28588c10c616fd19df87e8c112e0aa52b806b1162e2e15e904da87935408a16fd19df87b0d088aa68541426111612e209a505118769414c61dc50f789641c29c21dd1061a828d43b620935509c6811612e209a505118748c11061ec375c2876947e0697850f788b73c3ba20c750ed865e1612e21fff3b1885424127a6af1051a878d43f6a15f4f5c2c25c4134a0a2304728ba2c11c60b250f7887f84b73608b5065a87e443dea1d750eea87423db0b273704b86b6161562a5850b8b856943e9209b505d0b82145c69a5858fff85ba43f39858584d28288c3bfa1ec3065c8220dad01a98584d28288c3d061ec30b7c85bf4ab45918585118570c138616fd302860616134a15a5048287a142d0a0c850b828239c2e2e1e970acbb5a1618720add40f079a17c10a1596d342c56942c2a16e50ef28c1f463be1eeb0af582cac195615bb0f9d889fc3cfa3ca1044b830f4687e1698c142c26942b4a0a23044187a0c3a46159770428239417d269210b128230c112e16630be28a9fc187a27bd3ce482c44a4021eeb0af082a5c165609590add87cf418f9e08584d28569413b21ed9044b82a5c2f8a2a7f0452abc164f7a5200e782c30042b4a0a2d0fffa8414128209c90ae4877ec2b8e09d705c087e043f5a0a6d6eec8e374641a68213710ae0a4105a83612cd187c5c39ea1e8b04c585c4c18720add04898744c2d16164b05c985d4c2c160c2b0bdab9ee4120a0a190f0d8246c16360b2b0f9587aac136a08db0ead8776c2f2a15550faa684163ffe8a050aa38751c3cce0967041785ebc3c3eddd91c6e8c834d0426e215c14820b506c259a35be487a2c1316171304898744c2d16164b6efc62816180209a50ad2b7fe414820c610b7db776471ba320d34109b8857052082d41b09668c100e1e8b04c585c4c18720add04898744c2d16164b05c985d4c2c160c2b73dc824143d0a0c850b82827ec3a0e09b50fa491004753a166b0fb48e67bbff309a50ad2828b42c46d3d90b74830e59472cdf904b68268c2b46174705b38e374641a68213710ae0a4105a83612cd1a60a43d16098b0b898745c12261d130b458592c3d0addf985c985d4c2c160c2b73dc737e61802157104d28569535f21e410f488264415f616671c6e8c834d0426e215c14820b506c259a3056e87a2c1316171304898744c2d16164b05c985d4c2c160c2b73dc824143d0a0c850b8287b1c2c4e09271d2fa9be611d60aeb059582aac16761d1b46d066be6145a1623427c859b43b460ba30b23a60a471ba320d34109b8857052082d41b09668c3c2e1e8b04c585c4c12261d130b458592c172617530b05830ad717184f984d2856955af20a870fa785abc71ba320d34109b8857052082d41b09668c15ba1e8b04c585c4c12261d130b458592c172617530b05832cc1856b8b973b085f9c120a09650632826d43e9237bf0b6d8276c3bb60b2b065587aac2ef6166b05dd82c6c7c021711048c8e2043cfa0b610be48edbc18edad798ab8826942c46a7b90426831343f0e1f230551880d471ba320d34109b8857052082d41b0bae44b3461cf50f458262c2e2609130e89830cc2d16164b05c985d4c2c160c2b73dc82414174a0c650f42832142e0aed91050b82c3c109ed8110f0d8246c2a360b2b0f95832ac3a560a7b055d831ec2cd60bbb0ad285ed411be746b04da87d2410be0b5f6e5c87b7c13be1ddf05ef85f7c3c9a14df0a7f85dfc12fe0a7f0bdf826fc157e08bf0b9f854fc2c7e083f483c85bf51f71907986168288c3a46ba91045e87cf4157a09ad063e827dc16da52010b9e63ee6c38233bf0f3b874a43e520a5ef3dcee2e5cec1a7b98ab88588d517208c50b83877c4114616a31c6e8c834d0426e215c14820b506c2eb912cd182b7439ea1e8b04c585c4c12261d130fd985a2c2c960b930ba98582c185609a50ad2833342f6ab8b90ef3b9d84188a0c65064285c15db22163905078263ce8d6095f6c08826d410be1e1b048d8546c16be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35490b0aaa3047c0186d5a4b185dd3f5ab545105116eb56144615750b7e91483d5ab0c9904726ab57c5aa0a0d0a8685694bdae2fd90622ac603c5ab09a56acaa03542bc617e30432879943aca1765420ca3894bdae2ee5174c82b742b960bcb048985c4c2d261e530b858542c2b4a09b50e7790844e8d654211d2c986ad645217770b4785e15e45180d5d6aaa10651c4a5ed7056e873bcd0426e214534bae44105a1e8b048985d4dfaaa15a541aa82c5c188a09b504d2856943e9225b12c2889e34b75224db3a358f2842eee6bc12c9e60d56be5655b0feaac2694120a096505d28319557c9ad558400830b43e8695550f648235d8b29955586168288d52aa09dd0aee8777417bad9558f1682cb5d2aba19505b76a557140a0c2d056e826d4a84664f324b18c33cd0426e21041687a2c1316158b04898744c2e260b930ba98774c3be6160b05458572c12561ed3061585b2c2daa9f95622a87f9c76ead3951d2cb4955772a090ee92ac25c4134a15a5061687ffc2f0af22965ca829dc15eecc2129258570c5d9e88d90fce823b43de217750e929dfab88ab09a50ad2831143e9225b12c2889e34b75224db39af879f47942096f053b88964187a0af748c2903442b8acc2113b767e56134a15a5048287a14190a1705126d87f9c121e0b8f109287d244f1a28ad61f06ee5614a2da410efe85dd5332a7510e5cafc1450c518b95f85082003e72b08010ba09466ba72b097104d2830b43c9a91852068a6654793609ad0bb689dbc445e1da50f789641c2fc2744aeacac2695d83217e31246ae4938b2bd3250b2b616563d06bf610fce6e657532a1e831d2c66656185a0a1d78ca6a656185a09fd0476855d3e32b0c2d0b0e878743d8616fd13a4686562b4a9895048285f943fca08150f5a826952d2a161704a482c3468fa9a15660a65a5612e209a50ad282ac43b0a1f8506228313c2e1e0ab7664abb45413b224cf0459832cc3d6609130e8982a4c2ea61cf305059fa8c124a1ef10470830d3992b09a505b29c6bc2ea61f5304898744c116615b312678e33c12eec0190afb66256134a15a5598a829241292166505b29c6bc2c2e17530fa98234c147209130e8985c4c11661e0b058987ad51e2b080104da961444b62b68104bb8266416c21f610b8887a0418d60b2b059d8ba04e6be1eef062a8e323662b8315050682c343c1a161762d087bbb062b09a50ad2a08542d0a0a39568a7b4575eb20976d68af44545d020b3b0f9d82cac19560c6b0af587ad5f22ada150b0b7e45661e209b5058885785e22a1e4d0f7782a35c081f1158fe68c8846bb1d1158400856943d6ada150b0b826d43e92ea152c2896ea468fa735f04bb87bbc3c9a2dc90fe68315413161e810e8987d8410520cb30f4c7685668fa9a159a028d3d3d42b09a50ad2827643db209770afb8a9fc4c6e1ee505f2858555e09821584d285694156e0c39580a87a143d6acc15840087ffc7292082d0f4a87a2c2b1624f5048985c4c3c2615530b2585b2c3d021f9d0ae18288412ea1db0d80ac585dc02aee990f77780563ffe0add7df287ad471bacfe50b87877f4105aa7e50ae173f9703c2b7e50f418313b6fcb1fff1c6e820b41386a7e58ac587e742e26164afdf2c2694190a17050b87a0784189dabe584d287ffdfaca0ab10f4282c14110a0a85506ca38953e4a9de50babb3a642c3d9de58fffb5b9482420b9f0a97820dc2a9e3e030bb385e7c198e166f04cf879bc3ece1f1f0fcfa2aa4e722caa938c182434105a1e8b0489b6044489a1e1b0a8d82cac19561d2b0f7585dec8ce209b5183e9048ce07a1776eb72c7ffdbeca159f0ecf8551c3cce096704eb820bc175e17af0f0f8327c111e164f0f5bb2aa4121a46031c92856943ffed8110f0d8546c16560cab0f7585dec3cb6484f183e8c87c641a68210416a0d843c9a1e8b04c591b8412261d130ee9874cc13661ed30659830acef061d770a8c85f149a461e150452877dbbecb0c010ad2828b42c465ed704e485724179208570fab85b5c2fae1d9704cb87c5c18721cdd050c8786c12360b2b0f9582e6c2ef61d9b61b287e8c154a7980e1b2c5694104a2deefeb2c7ffd0cca0a0d4ab28215c3eae16d704eb85f5c2a1a34494e40655963ffeb96574b2820bc2a1af965af6b854bb72cb1fff0ea385435bd01e96584d287ffd3cca159f0aa38799c12ce1ed70fe782ebc2c3ede65633287c154d49de658fa1abe933ccb150d0ad2a6a0597025ed7058b879bc3ece1f1f051cac6034ccb87e90bf7719962c1a8a68c332c200412e21fff613283204150208f10a788571c3cce15677132a4996bdae1766f132c7d0d44cb1eb567827099612e209a50ad28288c3ffedfa50ec682e342f1a08470bd38755c2eae09cf045782abc103e161f0a8fb3a64182e0bcd0b42832142e0a1e8b04c5822dc12261d13061c82a2c3e160add6b70b666415dddfa58f5ab8e933f4b154105548ad1b5f4b1fff0acf8551c3a8e09670f6b8275c3f9e082f05d785ebc3c3eb7c8ddd2c569410ae1f570b6b85f5c106e14e730d28263429ba0a39200f78e96180209a50516a1c9541b28e254f92a8a943e0a1d055352bc694139215c905e482f1c10ae1f570b6b85f5c3f0208370a7398694132e1d9704c685374a729f1a5b7afa6a059702ec192f6b82c5c2cde1e6f0fb387c7c2a5e9b810aa7856941472be8136b285ddb6d4b15a53b6785ddc3e92af58d352c7ffc2b3e1d9f0aa38259c13ae082f05d785ebc3c3e0c9f05cf8245c111e098d394ab2a03454b15a50fffae2942b3e1d9f0aa38259c13ae082f05d785ebc3c3e0c9f05cf8245d14d2a4a584c685ed4e09e161578ac6e2962b4aef2537afa6a059702ec192f6ba2aa4162e166f0f3787d9c3e3e152f75c89d1ad7d0265830bbb67c963ffed0d8f792c215c3eae16d70beb820dc29ce1f1730d287374131a0c39200f61c96100209a5061687d0c2d0a0c850b82a8c943d920b970aebb4c9671ba6e213190a5893464b89250400825c4185a082d04c58562c3a261713042987fcc3e16) (ReplayFast.packedGroup 6 0x4d01045c85c4c12e6158b0549a98341916dcf4cdc6c5694145a1785126da78d451b638690eb68badc1656167d0f7585dec153a84b0dec6c56943bfacc21048782bdc2f0acb94c6c6c56943ca616d3053985c2c3d160ccb5f4685bf43bfa090f0bc28936de4529e35146db25d574eafb810a8d832ac2cd6171105b09ec44f9e20bccdf46c30b42b861ec30b0ea09d416da08ed0a768e68c2b4a0a2d04b7a2bd4121e1785126da78d451b638690eb682cac2caa1eeb0bbda12c3651b08010ad2830b414461fff5846824542a2a1d15058a8295c2e9e0caf04d782ebc71ba0a3904daa51d43a5e159d0eae83174729215c30416830f418c61e8b18418244c3e7a2748d846e4c34641a91350400825c59d6a68217bea9b88471ba082d32799258cae421e8b04c58244c3a260b930ba9877cc2c160a8b0ae5830ac2daad3951d2cacc35172a0a2105a694e9b661b080179ca87a03261bae355eba78c361002cd0d04409097d5c69fd0d8b8587c2c12261d1305c582b2c74fdcd0d8400830b43ffeee0d048a854543a2a0b150b8a85a1c194e0a570ba7832bc135e0baf05f3992442b4a38dd5bea85cbdbc1a17e50fc2a21d42c1e159d31f077836151ac2757b6a7b837841a9af5561073836185a1e8b0ac58244c2e260b8b0b659bdc34c1b0c2d051185874110682750e91823b42eda097105e68553415ea1ef10aba888bc1116171305157083668929af50f2ba0fd4165e09a50ad285dbc3ade0ccf0ff38561c3d4e1737553a93a943e9258510416b3fd42b3a2e81059d87cec11767acf0595832ac3d560a770475857ac2d5609d91cd19d6c412deb375054688954121dcff584d285694a8e639a33b7abba04151a1d850fc282e3c121e1dfd45a08f9fc3e3276730b8982bdc2e661db30bd4878942a321e590b1a8596307eb16e90bb785694165e1fe706228561c3d4e1d6f691a85ad4199e1fe7060085694145a1f4913c6896c4b0a20add0f3e859f5e79224db146da69d470d2151b0595832ac3dd608db0b35a12c416220a9d06508ed035deb0a2d0fff855b412fa086f054f8767d35021f436d7a71bd63d061fd17d7ac7b0c487e1db0ed7ac53bd35eb1eb5675a7abd6134a1ec54a1a82dd315eb0a510ed885ae42eea1f791d2c878e416160a9306397f3d63a4615c516cc773d674b21774ce7ac2694120a1e850b42832142e0a1d170adb82a3c129e15a5056eb83d576ea80f50e9585cac3dca0be5059587cac2b36179b063c99c1c1809e0f58bb482cc4d69a2aa8c07ac569576ea1d2b0b95822ac16561f2b0655823ac2b36165b0bcd857ac61e22c5f0a72832944892383eddbac300456321541048d87d4415521f2b0ecd829e366eb09a50efe82b143f9215c35e40b0504be620ccadebad124549a2ed74cebafb8d42b85ed759a028990c76ea1e53048982e2c2b96228f77248b90c6705c57584d2830b4158aa13504898242c1716f17504d6725d62b4a17851c9b7c5d612521eb90b39825cc3a260a9305658322c2b86b9950f61779d6bdae1f66cf3ac28b42ada9a80d73ac2c14110adf64c73ac3004145a09c90ae487724179217d705c087eb414daf874dd3ac56942c2ac208cd3ace6a41459ea758b3582c4354eb1e8b0ac58244c2e260b8b0ae585b2cb8be228f7724709d7f5422e80c13ac30b43ffe09ad1dda87e7338eb0a8d44607b1d611d6a6f9059582cec753df4758ad2830e415bad874ca3ae44d5b0ea08c9052b85d5d70e9f875da4087c5b70ebcf050f2b761d710ea0915062b82abd9e0a0b2ec43afa8d540ea1dc7065385e9d9e0a1ea6d03aed8d5bf6a1d8d05ab832bdb7a9dfb5d85a825c42b4a0a236ada85ba5626aa93505c685e343f1a1d5717a78743c3d16098b0bc28244c3a26160b05c587c2d3c6a0c2d0ab785ed5a3c209ad04da8936d972a28db1c3487bdc16560cbd0f7585dec166ab5b58fcaa12c3ab6b09710511a4ad5c36a0b8d0fc68755c116e2f4f0f459757c1226160b05c588a3d236a25431421646d7466a0c2cf0dac2005126aceb5535a87f9cdc42347d0b2b85cdd49a2423ee75ac2004185acf0537108e374c6421ec94b1269ad62b4a090f0b2b85cdc3f0a09b50fa496144105a735f0ac59757c12ded2b58b899f17b256b08010616854543a2a0b150b8a822bc2a5a1d370e97826943ffe4963041687a2c13161d8b04898744c152615cb0ff98552c2de639497d6aaeb543faa093d04ecbab53616b08010616a0cd5ae6abf350a8a85c543bfa2e48df9af3cd59e0a1737186788a3db481cf358400830b43d9209c762ca75cd612e20c2d051182e343f1a1d570457822dc5e9e5d5f0f458562c122617130b0582e2c7cfe15fd04d6a8cd6163a151d059a60cd612e20a230b74ac4d5526a178d17a78262c2b161d130b8987c2c2c9616cb0ab7b14d6185a1fff0efeb47842b861ec30b0e87e73526b08014deaa24d61902cf050b536c4d63e4e08af601a644d610020881571a684d63ca60a730665876c415721f790f61678d7d0523e00f71afb9248e21ae358400825c43e020af1631a6d8d63c8a17970ba78273c179e9c34e31af3c14130d86358fff87b5c3c3e089f5fc887dbbd46b0bfb0f8385a1c108e1e47761a8561ba46b09a5601a85e5c2e9e0bcf0b17be5943e8617e34e1ac333dd86b150d67826b0d6134a0905064285c14141ed81104c7650d63d7254e30645690d6180209a5064285c14141e098f1226afd043c36091b059587cac17361d9b4fd285da416621ff8e01ac269537aa0b5706578307c3a3eaaa90fa185f8c2a1adbd4fbeac88341215b7d58511820b43d1609130ae59514414461d23044189ec3b7ab8a050eb766f56100209a50ad2830b555aa15150e8a82c542e2a1eaf0fd7854b43e5ace250fa185f8c15ba8dd51f2a831146fe18dd58ad2a1754188a178505f38583c3bfa0a51436a61756134a0a230fffbdb5417ce1e850e978e374105a1e8b04c58562c12261d130b898572c3fe6164b0fce8570c13868ed50e9182d8c4e918ed5bdb88288bedab15a53e2885cbc151a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15bb0b8882b543cfa21c17a2863c778e3a1707054385d1c3df60cc70a6e9cc638e3b09710ab8856942c461ef10ba987d4c11a60cd304898744c2e2608930b8587a2c105615b305898542c3f161f33728e85d143e8a1f4f0f178779c2a5e16450b09a77a3ca3b0c010ad2828b5e23a1f15044a829bd323b1e6f0bf38584c2c8a14dd3bcb7c477023a15a505b387d9c3d8e16130a6e8adfb023b15a505168588dec3a1f7d0e8b87e7d9c3b16130a6e9d49bec3be81d530e87f9c39de14dd230c698762b9a941d6d0e82c5c3c9afbe8ed0ec20042b4a0c2d2c28973e43c9a7cf153328e964c3821d8528d2826b42a9e17fd2d31829a42aea17770a8c87a5580321e810ffb82f842cb1941d974085374f59e1777058b87934f9e2a6652d3194693d03b22a958346a0762b4a0c2d051187ffc195a0aad0f6e827742bba1ddd05ee8291c3c8e0867053382b5c179e15af060f8227c153e1e9f0b0b9c6bc147216450ba987d4c11a609130e8985c4c11661e0b0589b4fb43d6a0b6ee9f6e3c5416dd93ed86168288c3ffe1f435cf6832b4155a1edd04ee857743bba0bdd05238791c10ce0a67056b82f3c2b5e0c1f044f82a7db2a9b9ed84b8856943ffe9eed0aa38751c3cce09670f6b8275c105e0baf0bd78245c3de2a4d10f5b831150c699eed8600825c42b4a0c2d05168288d5eda08c904e4857243bf617fb0ae382f1c10ae0a570fab85b5c2fae14e70f78a9344147217530fa98234c15a61f1704898744c2e260a9306228306411660ccb0415854ac3f161fcb0f0d8546dc15a0b2b0655856742ef6166b05dd8f804136ac4d11c4085c443cfa167d064b82d84187a1f3d0acc8b66429da2b6f0e9198b7c39c5af6d8400830b5815ada6d0b5abadb42a2a171506438540467de1753048987e4c2e166450f5b6d097c12e21ef10ba98234c15a609130b8982a4c1996082b0fc587f2ccb2e15a50b11a15b43b460ba3066b8785c954aa4d1705685adc2b3a0c451d67615b63d6a16575268b82b48c06159d0ac385694145a0a23066787a9c29de1d6f0ff385cdcb0a20c4511d68e1a451b6278d12d882cac613e3ca10b3e87bac3d760c3d42588b664153a1d230eb1876f3b4db080104b8830b5a8daa86d066487b242bf609010f7885d4c11a609130b8987e4c14e6170b0f458542df78215cd065c879342aa2e4d0ea36c2004185a15150b8a8321c67de1753048985c2c3d16fbc10aba6a1b612e2afad0b2387bc42ea608d305698244c2e260a930f458332c10561f8b0fe5a82b42eddafad84b8aaeb418c21ef10ba98234c15a609130b8982a4c3d160ccb041587e2c3f96a0ad0ac36aeb7db5a0a8727e785d4c11a60ad3048985c4c15261e8b0665820ac3f161fcb505682cbbdb5b080104b8856941472c6ad0530859843cc20afb0b8387e1c2e8e1efb5b5687fed54ea15a50ae687934136a1d872c2882a358b421d850fc28541c3c0e1dfd1f3f85c4c15661db333e988604180ec85105036dab62b4a0c4504da82b74b0a24a1ee356c25c43de217530fa98234c19a60ad352688244c3a261713044982a4c3d160ccb04158782c3f160bf30fe5a82b5c15a16d50ace826d429de1d6f066787a9c2b4a17370ff383114475a585113c6896c4e6be167d146d825bc70d21f3d05958e3243dd6b5b4f056e75d41859a0adcfd0affa3815b080104b88569419020a810f888224419220a910b4885bec3a4e08a705d38319c3ace16c7051c9109c2b4a09b52c28bf4b42f8eaa750ae687934134e0a8d62d087e14144e1dfd7e8682dd3fa5b15a5062282b744f1a735f11d6859f43cfa09a74d3a87935d52215cd0f1387a2c3d060913181a6e4b610021fff509683204150215c704338799c2ace92650fa1a89942d4da12d8fffabbd56c5a0bd70acfbb06456fa16cb0b898562c105a1eb504776d8b61002ba2d0b408235d1c4a1f433c79b3ad42cadba2d8ad287ffda19aa0d95866bf73412ce09d7041782ebc2f5e1e1f044f8327c173ee82d0b5a9a084dc42842d048b859142b4a1fff5216857bc3e92f1590fb7690b62d1ac8692e67610b63ffe684f25c087dbcbe56d668f416c56943ffe1f6f45e6bdf34724ad6690f5b829153f9a09170f5a9a084dc425f2b1a7a67f362b4a098d6540858547bfa321efbe6fd7a43ffefbcd53e694b7c122da7cd8ad2859143e928658fde6c56943ffe6821371099c9c122e1645525262f362b4a1fff050a9733c131a0c8d048b857bca5be4602fee6c5695639a0bc7042b8295c3eae0ad70b6b820dcc34a1e570a6e828e42b4a8e750b7482915acd2401f04c687ad468fa14e7371097cacae41b1cdc20cb2e04bdaece257cb2b79d555521e6f0e77826942b4a73913410bdf54105a49630f458262c3b1609130e8982a4c2ea61dd30ae587b4c2de6d8cd1a249a13c162ee8cd0ff2820543b0a51a50aa7a7335059b1ed904ec87fdd5fd21776ce66c200412e209a55b529adac2fde3a5979ca87a0418422f550f7885b14b5c6e9990bbb763371552d2350edb7a3366892684f058bada94d6d6a664d866c77ecdebdd0cd86168288c3ffe1f4353a6832b43dba09dd0aee8777417ba0a470f238299c15ae0bcf0ad78307db2aa089ed3a6f8c35651a16b5212f992457aeaab4d51328333b569b8b4d51328795b169b484f310b9866c8c0665970f5aba533469b08010616823d4a4a21e9504d687a04150617d17d7a735362b4a0a2d066685e15bf929b8d7914a78d449b628db175b9d88c613e158d11cd7a536134a15a505168288c3ade1ea70b9b82b751b1a09130ba985ecc12160b8b0ae5824ad7b1af84d056587b2c139626430e898224c152616730f85830ac13260b5366268243c2f0acb954dc6bc8a53c6a24db1c34856b5f70228db05958badc3d76309f0b3e830f43b7a1d637e7a7313610020a510ed8828842f4208c11eaa85dd43c72c6f51d2c7e1362b4a0c2d05118570c3d86161d413a82db411da14ed4dc6981d414a28f8d053b9eb3d7eb215855dc08320c3d061d231d2cbabd31f1b09a562ba82b143c72) (ReplayFast.packedGroup 6 0x917d0af182f8c2fc608650f32875942eca1f65506ca3895619a9f2540fe8571c178e0857052b85d5c3eae0ad70b6b8275c17ae17d7041b8bb945d3215cb04898794c2e161e8b1a24a39d52902c9fd0522873742d9a401f0646826342aae14e7336d97e9c3ba216b10be887f44b8b6df64e4fec56951cea9481052287374803e098d0a73b1df5785181fd8fffa8df53dfa8419044f67bf7b6fac8fd4f3aa4994bdaece995554b79d5d832ce257cb29a0843cde2e996c668572c3b960bcb0be587f2c12261d130b898224c152616d3045987a2c17a615b30fc587ccc15a63449467e9ce048e418cfd858b8569439deb6a50fa4826d4fd8217ef0546b26043b0a51a50aa79cc4d5eb21776e47ec7ffc2b3e1d9f0f338259c105e0baf0bd78587c3c3e0b9f34108ba64dc429e810ae58244c2e161e8b0fff83234131a15ef048bb1df6cc421dcd3ccd9166c56dddb7d8fff85b35a2fa159f0ecf8799c12ce082f05d785ebc3c3e837cd1bec7ffd97020c9ec1bec7ffda2fa161f05cf8ba653d0215cb0fe58244c152616930b6982b4c12e21fff0646826342bde0917336d9ee6cbf4e1dd10be887bc42f4251c10fb7745f6bdae7390c8bec25c414461fff459e85bc43c8a09450aa287514168a0b070f838549c164e0b970fcb8753c169e1ecf0ae78773c3f9e0c2f0517becf43e8609a50ad2828e5b70299bd0b748233d84fa15657eaa709f6134a15a504da82b7520fa15e749de87d24188a58512dd489e344b62af3d126d87edc3cfa167d1e508244c3e7a9a750fbb826cc2a3616d90aac832ac2bc2ea74c83ec26942b4a0ab104a48c7dc105a1e8b04c58562c12261d130b898784c12160b8b0f858592c2d96cbbd1d2cb14d4181e178565cabc8a43eee16d90fdb72ef639eacd4d0607877f414a2a34cc9dec56943ffe15e70fa483114b0a2f0bd13c68936c3c9a1e7d0b3e8573534ea1e8b0ac5baa44122617130f47855cc2c9616cb1d87a1653337b09a5049b85a14136a09a50616ba2f4159edabd04a4820b43d16098b0ac59757c12261d130b898784c171608330aa9824cc7cfe5c5f1a0288a3c3bfa09fd0b8e8e4f42f61dabd8400856942bcef0bd0546876143f0a1e8f0607877f5f17a228f05c585e2c1896ccd104898744c15261d9104a8829cc3ae60c930f409968c18d21fb7057ca36058f01f8bdd79e8244c2ae60b8b585e7a2f63c9a15cd0ac5b4ad4babdf0bdcad082b3b617b15a50616876143f0a1e8f0607877f57902162904d685a0c14d216f8d79ec56943d160ccb0ae68570c3c9a1dfd05678303c151a1f8564c07ecf6134a15a54f92824bc12921613659ed7fe42bcd8b3d84b8826942b4a0a230fffafb743b1a0b8d0bc687e342f0e08470ed385e9c3aae175704e7822bc155e1fef040f8587c123e151f631e824149a8e15cd0f458262c2b1609130e8985c4c3c260b8b041987c2c2aa609330b65ab8f42e3ece990b2282524182dae3d84d285695047a1d0f0fc285e14182e08b704a4b97738c7b8c3d26a3826942b4a15cd04c58562c3a2617130f8585b2d047a171f674c8584c12925ff9060b608f6134a0c2d0642877f43d8615750ae1823b59c198c3d8e87826942b4af3dd0524825243f4a1565060b828e5307a859d0b8f660f6185ae7dd0ab787ad42b9a1e8b04c58562c12261d130b8985ecc2ae60a8b05c587c2c2d96163968f0826b4f5e23c4d0fc782bbdd8ea9c74f3eec22dc2ade1eb50616857343d16158b2eaf8244c2e26160b519a9717be7bbce9905e687d0c3d16098b0ac58244c3a2617130f0982e2c10661553049982695d3ba0c170f42b977543ba08b6f2eec30b4680a4c3f11479717c2f62171d12a18e4f3d3bb09a50558a8774116e1685261f9717c150695a10577687762ade1eb50ab7bf555e8e9bedd84d287ffdbaba090504b285594174a0c65736e8227dfaaa1f6ef36ec26942b4a0a2d0b11b0b7412da156d0fbe823f429fa09a30ad18231c16ce9a810b42856dc18729cf4e16eef374183efd550eb76f376185a0a2371aea4d7591ba0cad055687b7413ba15dd0eee82f74148e1e4704338299c179e15af0f1682cb5d2aa1e9ee46eff55439de09a50f4285a142d4e460353ae8261c2b0e176f0f53823bc165ecf5d55f2874bb9ebbd75d0b5ab00d59d6a1736ebaeeaf942e6e0add4fca69d762ae216230ba287d14118a08870b9387d3c2f9e1de70a9b82b75486a348d561a64d7615aebd5cf1aec26943e865ed75dd282a155ce9bd5dd5f28795bbabb097104d2856943ffeb92d0524859243c9209490fd28599416ca815d04be82d1c2ace0bd70b17831bc3a3e169f0acf8545c3de2175304898332c56fa859d0bcf605762b4a1fff49f6aa075ecba09d7041b8539c2c8abba4fb2ec25c42b4a1fff57ce8767c2a8e1d470f338259c105e17af0f0f8327c173e09170f78859142ea61f5304898744c2c661e8b0eb9b31742d6a098d0ae6879358b4215eee62efd174909e805cfa2ec56943ffe0a150aec9180c2fb21df70ebb82634bc6e16710f689e2dc2b3a7bb90f9d822ec97720cab0f558223c2bd616ab3a5b601763ffe25b1190f82634a3ae22a90af76be7612e215a551ceab6742bf609c70ee385e5c16ae0cd70eeb87f5c11ce1ef10b09828e42c8a1753048987a2dc73a16570f5a88aa3c73b562f04ab68e762b4a09150ba7832bc135e086f0b37a167417cdad9d8ad2826d459def99d0e938229c174ee59d8eb385b1c2ece859d8b0997fe3f33b15a50516b8a75433a0c470fd385abc163e1f1f050b8584c2c8a0a39584e686762b4a0a2d0b11b9a7412da1f7d047e8231c16ce1d170fcf85914131a14dd157d87f0bcd3b0c010ad2828b41472ea9d0f8a822543e9e991cf54eeca75553b15a50a978584c29ba636ad94edce4429ba7319331478a76180215710ad2828e5093a0a410ab0875843fe20809046382b1c13f673e51e8f831ac16560b3b3c409598b093b15a50516a3c743f4e16af058f87c7c142e16130b22ac27629ba098d157d8889c16760b2b06358556c2db6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe59cc6c1c26942b4aa9030524859243eca1fa50b328559416ca09cd0566b6a85f506c6830ec68311c3f4e16af058f8285c3e3e20c9051c826d42c2616450a6e85d4cec222afb048982b543ade22270bf982a543e760cab375171a0e2b4a9a836d417ea0e3e9e1e2f554e76a0e1472ea82cd41f05a43ecdea838ad2828b42c46c28304b687df4118e1f9f0e8b826d59c39c283c04185c7c3cde0ac7106485d4c3ea608d3066982b4c12261d130b898224c152616930b19822cc14e617f30b858292c105615b30eb98782c2a560b130a8587e2c3e661fcb17beadc0b010715a50b0985374803e1645261682e144e2a15176a7487f9b6e0708010ad28288c5fb2179f0bf7826d55832c5a12c28876dc3b0a51a50e778553d1a06a3030fe49698d26d21d22d181c20042eee1519600c87fdc2f5216591c6782f842a6a86a0c681c2004185a1fff33c0b15a4606e09e90bce85874143a1e1d0afc9835c12420cb4d481c269541b29e75674caaaa5bceaec1965c0be594bdae2fd90f3785fbc6892ac036601821943cca1d650bb28ba645dca15cb0ee582f2c2f961fcb04898744c2e260893054985b4c11660bd30ad987e2c3e660ad362d0856943fca1d8528d28553c39deb80339899db3b580773916c667300e2b4a980343f487f94102a1d8528d28553db0061cef29f1ae00f35321776ec01e0b34134998038b5ab9a73d00715a5042b87d5c2dae17d7041b9869429ce14dd0b228d124803d800384d2856943ffe) (ReplayFast.packedGroup 3 0x2f6a80030506854342c1a1d0d5c21b310d7886c2437921ba00dc485f2438fff87b5c3f9e089f70217890fb542fa8376217090e16ae1ecf060fb810b7887092f0f4f87f5dc085ec438ad28584d6885cc438eeb828bc153ee042da21e110d4886e04305a7b2cf348870c572ffc8239b088715af2ffc8585b708715a50fff877ec2e0e0a870fc38591c2a8e17470f7da1674198de0438400830b43ffebb83048a854543a2a0b150b8a85a1c3e4e0ca7052b85d3c115e0caf04d782ebc10de166f27e482f9b770715a50fffbf60c3b3e1d4704b38275c105e17af0f0f8327c173e09170af7859158b41fd838ad2ba00d1b061d27045382e9c18ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 85, 92, 97, 136, 145, 201, 204, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 201 ||| 2 ^ 204 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h79, h85, h92, h97, h136, h145, h201, h204, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b46 b48 b68 b72 b100 b102 b103


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 48 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 48) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 48)) (b48 : f 48 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [96] := by
    by_contra hno
    have : (pos 48).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 96).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
