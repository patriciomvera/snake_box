import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(38,false,false),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(38,false,false),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,true),(31,false,true),(38,false,false),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,false),(31,false,true),(38,false,false),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1


namespace Packed34Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,false,true),(55,true,true),(31,false,true),(38,false,false),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,false,false),(55,true,true),(31,false,true),(38,false,false),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R2

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))))) (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25840603766799) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417976457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644171) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532))) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59927477723149))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013))) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 128107132035269) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 51132458639373))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912724066449))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 1744981)))) (.fork (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 64327672045637))) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690018385) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 149311194236051052899713198))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300565) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 69827109511223) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 136905775456441) (.fork (leaf 141303956283625) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))) (.fork (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4325727))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (.fork (leaf 4407695) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4538829) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 1275109379))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 117877573070759544562450567) (leaf 79791760605869319544422404))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 42334217707533)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 119691183188135269071143044) (leaf 9346855575561))) (.fork (leaf 114908697059469) (.fork (leaf 114910844559501) (leaf 30238650327047)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (.fork (leaf 101715094462613) (leaf 123318403314792081432674440))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 53330676293649) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 127005338427527))) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128105521160359) (leaf 128105521160357))) (.fork (leaf 130303739125925) (.fork (leaf 34637770743823) (leaf 131404458746027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 64325524299827) (leaf 64325524299797))) (.fork (leaf 100617327796375) (.fork (leaf 106115288719529) (leaf 125907840311429)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 119311039013061) (leaf 128107668971721))) (.fork (leaf 121510062301325) (.fork (leaf 121510330785989) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 117112149942421) (.fork (leaf 121510330671253) (leaf 134704470204565))) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 119311441666201)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 64328209031237) (leaf 134706081079523))) (.fork (leaf 135805726941411) (.fork (leaf 147498100659037338362216616) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 62129722695729))) (.fork (leaf 68727597867061) (.fork (leaf 139104664461525) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 66528440279095))) (.fork (leaf 140204310192311) (.fork (leaf 16846250203) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 139105067245789) (leaf 141304358985975))) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 154751987681179281534091488)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4342041) (leaf 4260217))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4440469)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4489629) (leaf 4456863))) (.fork (leaf 4506027) (.fork (leaf 4489647) (leaf 4522455))))) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 4555241) (leaf 4456943))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4522485)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4489729) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 942099) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 136350717116456) (leaf 11543470124)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 136351119769646) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 136352864600136))) (.fork (leaf 136353133035596) (.fork (leaf 136353267253326) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe5c065d0d2e82970097438bb062e022e8617410b800bb87e703e740f3a1b9c0b9d01cec3b381b3a059d0cce04cef00ce0f4e83a740d38353a0a9d80a707274193a049c189dc1138013a1f1d078e038e86c760b1c031d0e8e834701477c3238123a011d0f0e070e818761a1c0a1d010e870703077020e040e800743fd81fda07ed86fb02fb407da1dec0dede05ec19ed04f6807b07bb41ddb03760d7682bb405d839db833b013b431da08ec00ed87db03db40eda1b6c0b6df80db075b41ada056c196d04b6c02d83cda0e6d03360d36e0a6c026d0e36831b011b430db0436003687eb41f580f5bc3758175a03ad0ed606d6816b619ac09ad00d687ab03ab703560d5682ab40558395a0cad812b062b4115a00ac1f2df0796039686cb41658065a1d2d834b014b4325a092c012dc3c581c5a062d0d160516808b61c2c0c2d0216820b000b787f303f340f9a1bcc0bcd01e6c3b981b9a05cd0ce604e6e01cc1ecd076681b306b360acc02cd0e66833301337f0c660466803343e981e9a074d86d302d34069a1d4c0d4dc0a98329a094d00a60f2683936064c1a4d0526809307137831301134309a084c004d0fc6c1f180f1a1b8d05c601c6e1d8c0d8d02c6866302634031b0f46074681a343518151be028c1c8d0646812306234111b00460f8683c340e18361b82c300c343a1a0d0c050d0c86c1218021a1e0d07060306f0d060506808343818181a040d8203000343fea0ff407f5c37e817ea03f50efa06fac0be833ea09f500fa0f7afc1de80dea1af5057a017a873d60cf404f50c7a823d003d70fba07ba81dd436e816ea0375875d035d40aea19740975e01741e75073a819d069d414eb013a0e3a831d408e830eb821d001d43f6a0fb407b50ddac1768076a1db506da02daf866d026d4036a1eb40eb5035ac3568156a02b50e5a065ae04b418b5045a802d07cd41e6b039a0d9a82cd406683a6bc1a680a6a1935049a009a878d60e3406350d1a828d008d70e1a061a810d43068106b001a0fea83f540fa837abfc17a807aa1dd506ea02ea8675609d401d50f6a83b501b570d6a056a80b5439a819aa04d586350235401aa1f540f55e07541b5505aa80d5075541aab02aa0caa8255402a83cab83950195434aa0a5402550e2ac18a808aa1855042a002af87e503e540f2a1b940b9501cac3b281b2a05950cca04cae01941e95074a81a506a54152b014a0e4a832540928312bc1128012a1f15078a038a86c560b1403150e8a8345014570c8a048a804543c281c2b030a0d0a828540428382bf060a020a8205400283fca0fe581f906f9417ca03e41de5c1bc80bca19e504f200f287b960ee406e50d7282b900b9787390339409ca18e408e50072c3ec81eca07650db205b2e03641d6506b281590659412cb00b20f32839940cc834cbe0a6402650e3283190119430cb0432003287e941f480f4b86e902e94074a1da40da502d2c3348134a01a50f520752f03520d5282a940548394a0ca5812906294114a00a41f25c1e480e4a1b2505920192c3a481a4a05250c920492fe01241e250712818906894144b01120e12830940848104b800907f141f8a07c41bc505e2c07883b8a0dc502e20ce2f04e200e287b141d880d8a1ac582b100b14398a0cc404c5c3188118a00c50fa207a281d161b440b4501a2875103517c0a88328a094500a20f228391606441a45052280910711706220222861141088008a1f8583e101e14370a0b840385e1d840d8502c2866102614030b0f42074281a143508150b80a107214190a048418858221002143e0a0f040705f86c102c14060a1d040d050282c3208120a01050f020702e06041a050502808107014180b02020402800143ff01ff3c0ff037f20bf901fc0efc837e605f819f904fc807e07be7077c037c86be415f005f30e7c067c813e431f011f3e00f81f7907bc81de06de416f301bc0ebc835e40af032f3825e005e43cf20e7806790d3cc14f004f21c79063c023cf0c3c043c801e43f701f7207b986ee02ee407721db80db9c0b70337209b900dc0f5cc1d700d721ab9055c015cff872e032e4097218b808b9005cc3e701e7207390d9c059ce03381d39069c814e064e41273009c0f1c838e40c703473c147004721c39061c021c860e6083800390fec83f601f670dec05ec80f643bb01bb205d986760276403b21ed80ed9f036c0d6c82b6405b039b20cd981360636411b200d81f59c1eb00eb21b5905ac01ac875660d5805590cac8256005678796039640cb21a580a59012cc38b018b204590c2c042ce00581f9907cc81e606e660b9803990ecc836601667e1998099900cc87a603a640d330d4c054c80a6439301933812606264113200981f19078cc0e3036320b19018c0e8cf068c028c86464123002321e1983860186434320a180219c383018320419040c000c87fa60fe807e90df482fa00fa7c3bd01bd205e90cf404f4807a61ee80ee9037486ba02ba701740e74833a409d031d208e9803a07da41ed207681b69e0b6803690eb4835a015a432d304b400b4879a41cd00cd3869a029a404d21c680c69811a061a410d200681fa9fc1f500f521ba905d401d4876a60da805a90cd4826a006a70f54075481aa43550155202a9872a032a4095218a808a9e00a81f29079481ca06ca4165301940e94834a40a503253824a004a43c520e2806290d14c145004521c2906140214f820a000a43f920fc807c90de4c179007921dc906e402e4e19c809c900e487b203b240d930d64056480b2439901993c0990319208c900640fa483d2607481b4905a480d20752706a402a486524129002930f2407248192434901493f01240e2483124089030920849801207e241f1207881b89c171007121d8906c402c486626098801890f4483a201a2786a202a2405121c880c890244c3110111200890f840784e07081b09058480c2074241a1302840c848242402103c13e0e0806090d048282008243813060402048202400103fe383fc01fc437e20bf003f10ef8c1be00be219f104f800f8f0f78077881bc435e015e202f1873c033c409e218f008f1c01e03ee20f7103b80db8c16e006e21d7106b802b8ff0cb804b8805c43ce01ce20671869c029c404e21c700c71c08e030e2087100380fd883ec607b01bb105d880ec076c7836c016c4336209b001b10f58c1d600d621ab105580158e1cb00cb10258862c022c401630f98079881cc436601663e03301d310698814c064c4126300980f18838c40c603463828c008c438620c3004310418c00603fa20fd103e80de8f05e801e8877441ba00ba219d18274007443da20ed006d1c35a015a202d10e680668c09a031a208d100680fa8fc1ea00ea21b5105a801a8875460d5005510ca88254005470f2807288194434a014a2025187140314408a218500851e00501f9107c881e406e44172301c80ec8836440b2033238264006443d220e9006910d48c152005221c9106480248f86240224401221f100f110388c3620162203110e880688e0510191104888044078441c2303080d088284404203823c18200822081100080ff083f8607e01be105f080f80778706f002f08678413c003c30f70077081b8435c015c3f80b80738419c204e018e10470c01c03ec20f6103b00db0e0b6003610eb083580158432c304b000b0879841cc00cc3c34c014c202610e3006308118618600861003087e803e8703d00dd082e8407403b420da1816806684134201a01ea1f0750035086a84154005421ca1832801284314208a000a1c3e401e4207210d90059080c861d200d2102908648024878048078841c4206201a210510c044038420c2102100410e00201fc107e081f006f060bc003c10ee0837001707e19c009c100e087b003b040d830d60056080b0439801983813006304118200c01f4107a0c0e8036820b4101a00ea0f06a002a086504128002821e4183900190434820a400241c3880188204410c200420c00803f020f8103c00dc0f82e000e043b020d8005810cc0c130003021e8107400340e1a800a81014087200320409030c400440802043e001e03c0e0036020b0101800e80834060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5b19d4c77cc3d7523a98bae874f27b5309c9041a87fa4103215289cd4c252c3a960b4b0b79877cc3fe6083b05ad856ec55530b3d0ae985d8c16c60d230b91892a63b7a38a985d1854ca51530ce905ee4c2a6100235290b7982bcc62520981069185584665317630b3c828ec5a531df306154d4a6100237c9059e4e4a62de61fcb0b3c4c4a610020b3d05798556c13021dbd0ab0824e4151a0a790415830ac2c5609f30ef987fcc19d60a3b0ff58e604614137c98fe5820ec2cf208790bb182d8c2ac2168306918fc224b930aa11f404e726106a159505cc822d42ad60b6b0b79877cc2ab60c2b1fa4821e245931d531e64cb92414752cc98b79855aa699331510ab5493262de609f30f1582cac41930cf905fc4fd26167a1d4311844dd263ef20b790462876e2569309f30f0d4cd2618b60a5b0b79827cc10361e1b05e6874b2529315290be882602429327f10aad4f9261a1a1dcc9724c77cc19753649854985b4a4c9315ed0f764e9262c760bf30f2d4c926197622498ef98596a789308790690859e2689309550682491263d8a1f789c24c5bcc3e560b849824c3004180e0a070483829ec3cf61f7b063d82b1c3fce1641056985fc42f6a1f249cc4c8ac448812989860088c042b9121898579826027d131dd319b88274c3da60b131544c5e4c2d65328986038241c14f61f7b040b87f9c4de13889840082cf43c7216391f84c76f4130237098fad89c263fe617f29d84c55ec142e33709984cfa44135123098fa1876f27a131ec91684c7fc42c8135098ae485b243d9216890af8826a24213393104154f8263d1209a89704c5bcc1075360985d68574417613a098400820d4183208b50ab582dac2de61df30579830ac14f220098f3087d8413012ff18f91894c4730127f18b798316a77e309f304554afc63ef6177a99f8c23643eb23df18bbe8b7c6157216409af8c5dac2ec60bf30b1d4a7c618f6097b053d855ec2bce0a171378ccdc43da53af190c885b2255e3337104e94cbc615a216049178c556c3ab62cf18b79827cc18b6179b1478c2f742a7930f184b08238413013f7199b8825d25ee3163b1bb8c22d44ee30bf30bb54edc61352153111c84cdc63ba60cf3047985aca5ae31e5904124d5c62b92173d0531820f43d620bb10a9887e1473620a7b068382c9c12ce09a90be685df412aa16050f238251c2a8e1e7b0abd87dec170e16a7057d8329c3ef217ad0ffe8300c14421e6905564e6c62b92173d0ec38591c3ef209050b0287ff412aa177d04d488ac672021d669e58ca4c42f352cb18b9e85df475a228b09c58c29ec13f528b18ae485cf42efa2c310ab38759c12621e7b0abd87ac4168e17070f68828146b2125319e2882012726309f305954a4c613e61d5a9898ce9442c8121318abd8759a7c6315c904fd857ec14f61e7b06838791c135209550b024b0c61802173d05ac85d642c8230318bbe880c62ef61f7b0bb34bf4618020a63041e825e43b0e0b870bc3829ec3cf6157b063d8341c19f60c870efd87a9c59a2164104988cb4275a309fb1568c29ec12cd32d18f58876c42ba217ac9668c30042b920a63041e82b444fc21eb105d8820842a6217ad04d485cb412aa096891a8c57243d621e450f688954617aa09a89ca8c28043ea129518ede8c5462de6155a90a8c27cc2b553e5185fc85fe43e461f509328c761c2ef13a51863d8a94614f61d869928c5fe42ec63c5185958b14613e60c3a9a28c7bf43aa5245186008572412ce1d670bb3829ec2af61f7b04fd8301c2e0e177b16f048e462b920d070ea38d64613520bd505224e6462b1216c894c8c7b246323096710c8c29ec180d3e91853d8341a5d231f790bbc85d6475231f390bbe4aa46151209a89948c228c12c52291855c85df27923173d0be18570c2ef92491840082cf4129a1e4d1a8882a0c13020bf50ede49c46106a0b3d0ede8320c2aa616530f728344a6a230b3d057985fcc2de61ff30af5820ec3eb61e4d05b185d8c150609fd0ede4884658220b629e08c20ec16c52c11859e825343c9a1df50541876f2602317390bbc4804614f60c7a9ff0c2cf412860b430ede49f862b920ad1051087ac42be2153104d44b7862d921ec90b20857c415a209a90f7487ac27dc309c90ae987e7410ba093c9d70c5b243d921e8905f8826a279c30801041a82cf416221711170082d146a4237a104c082bcc3de615f30bf985bcc13e61df30ff987b2c3f9615eb041d87bac3a961f5b15908bc842b5a0ac305b185d8c48c21f3d04fe87a347d012461841a82cf43b7a1683063c829e415ca15589bd0c2004167a0b110b888b8046a4209810579857cc2fe616f30ef987fcc11d615eb041d8752c3eb62b210ad682b0c16c617631cc08348c5e421dbd05418c2867d021e4d0b0e830325e4309c90ae9878cc126615289590c272410fe0adf0a944f4862e7a0a0305ec4d48610020b3d0eba82dd42ebe093f1a008fa046c4316f30af549886180230210f648581c3c0e157b05bd877ec2a4e0bb10be08773260430c010ee0820845f830bb11620877324f830c010ae485cf4107a16c906038581c3c0e0907053d855ec16f61f7b063d85e9c2cce09670efd87e1c3fce16410fbc85de417820cd90f5885df418860a43060e87b4c3bd208f30fee4ed062b920bb10ed8827447a831e3104d44b50618023a410b648581c3c0e157b05bd877ec2a4e1db10ed08573274830c0104d085e843b6215cd1620c77ec2af609269220c5cf43b861ec30bbe4c10618f6097b053d855ec13f60c070b8385b243d9215c905d8876c42cd21ee904d44e606135a1f230bb14c606175a160d0ee64fa062b5a0ac30b264da06178609c30bbe4ea0618020c070ec385b243ef2097904e182e84610216409440c2dec3f0d30818b9e831ec2ef60a7b0fbd8761c2ece1f7905e185df2460316d104e88b4062c82350184d4825ec7203157b0b834a406180215c90ac8876443d612e018400827242d5e09af0fd7826042a5215f31600c77cc3a95340184008272415e6094b04c0822fc2a51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db30451485567e9237091b6c4b9566bca1d869b2ac774c12ce1d67053d855ec2bce0a171bca4b15618021ed314f885f9c16f61f870fbc85de416b22df09bcaccdc42d660b930f694ae563bf637151412855ec15723e989acac5cf41a0e17071672829ec2af61d870eb387de42ef2175911484aa562e2616b2994ac574465f1229586838b394592b0a7b0b9c89942492b09d31c4ac224c2ef928958fc987b4a612b0a7b0abd827ec2e0e26e49b8ac5cf413f61dfb053d855ec12ce1787168aca8542ef93515853d82dec102e17e713784c45614f6157b0683877ec4dc93615856e831ca4c2b32490a9e4e85615420c78950ac5d643ef132158f4d8316c60293c15861d858ec13e60bf304cd8796c602b0cdd049e480562b261e529ff2c271c5fcb15c7053d879ec2f8e0c171fb84cf9668a208a291f2c20ec64ca2de58b798fee26bcb0a7b04e349796106a1fa3056a8761263cb15c90ae887b442afe09df04d449b9611fe1ddf04bf87efc45cb31691b044f396175a0bb09672c30041a0e1707053d855ec3b0e097b10fc4fd96167a1e2316e285d8a4ecb15d3041d8c9942de6175d055d854ca5acb3da90a9e4d59612462f2492b2c20d42ba615450f9a854f47ccb15730431854cc17b609f30b5d4a9962b8a08249932c20ec2c7616f305f98252c3cb63da90e9e4a1966f4a153d0e9e87d742eba35a49bd2c2cf418b61e5b0b7982fcc2ab6163b1952876f26b4b09c9059e8574c53b216f3041d8ca943b7a0b5b0ef98752c3d762ed89952c5d0c124609629e52c7d7453b12ca58bae82c8c3a7a3a4904b14a2963cea316906698fc9675f20d069792c5d0c2ec537259692832746ff13b25841a87cd47b52392505b14f4962f1209649692c23fc193a35c49292c5bcc1895392597048252a524b27f10a9e4c4963da209a89092c2004167a083b051d85bcc3be60af30aad82fac13021dbd04b08550c151a1e4c9412c300413f61dfb053d855ec18f6178710fc4ef162e7a2c310bbe87de454a2096696e2c33f43f6535c58600857242e7a1dd313c28590418f6167b053d879ec13f61d870b1382a9c2bce1fa70f3387de42ef22c3106218290c53e21ed30b6982ca411661e750f58876c42ba2384496a2c23e4130935458ae9878ac3e560abb047c854cc3f4609849722c574c179a082d040d8286c2de60bf3041d826ec688b1d630fd1854ca708b0a63041e85eb4107a09cd0fee87db417d927858ae48774c15a20b590fbc82e1c5d0a1e7b064a87a543c8e160498c2c7de42ef21f3916184ba1618021d870bc3829ec2af60c7b0683877ec40092c858f3a87b4a690b097b0bbd855ec3ef621049842c7c442a7d20858600877843e220a110b6f831fc3cfe16d70b208f41618f6097b0bbd829ec2af61f7b0af388416142e176715024b8167fc2171d1302c556c4fe21d3c9502c5cf43ba629f119b887e4c172609d31c02c5df4500b0b130b594c01616f617e69002c590462d20ad10f584dfe61802173d0ee985b8c3dc615ef0b698579c2fce0a7b05bd831ec3f0e21f99934859027df31641066c85df26df31f110fbb49be612ce177c9d7cc29ec2bcd2af98f3d8779a65f331690f5848be63e220b110b474b3e6139215d30bae87d745fb128f98b9c8590261f31e7b0f23483e6106a0935061a821926ef31d3d0ed9854ca76f31f030bb94ade6167209d50bbc8e1e42c892d79840082cf42a8617430ede8556c3eb616f30ff98322c2fe617310f988250444f3166104c04f1e616461532963cc7e542ff1347985f187c7248f308dd049e4e1e654a21d46943cc27243a7a17a90fa44fee6139215d304a582aec52d2152895dccf8242d9133b985068773247730af30af985fcc2de61df30ff9820ec3d761f5b15544fae62a4e0b7b0f034dae6675215f2935cc247468321d3d0eae88ae653b2153c9e5cc20d4167a15d304f28c7a42de61fcb0ab5820ec2cf20a790bb182d8c2bfa16830b91857e43b7a08b505ad875cc44b129398b13880442c812139848e8a3627c73158d0b204b8e618b61e5b0b7982fcc2ab60abb0b1d8c96278730c010b138249c14f6157b063d8341c3bf63b410b204bf662a52153305a587fcc2b752bd990048200267b3152911eccb00416b53dd98bd187e8c3b7a1e230a994e7662d4a15c494ecc27242ba6094b055d8bb66503215289b6cc200414c20b6104c04ab66114e32d98f3d8789a45b32a910b204f36614f61f26966ccfa4462d134d984008758418c20980946cc27242ba60af30af985bcc3be60c5b0ea587aec68321d3d0a9e8b566703215289aacc5bcc44d125598ae4856742d9a2e5910acc28643c3209a8972cc30042d921ec90bd08b42254b31d73045a4c9667fc22aa8912cc77cc3d761532962cc757468b315730a99491662d8a1ec50f778eda418dd20598a9485dc43e912f998f3d8281a6f330801048e87d242e9208f10684826027b331e470f3d82e1a6b331fad0ab64966618b616f30aad8fd24663121998ef98592a7d3317870bbc4ba6618b61e5b0b7982fcc2ab60abb0b1d8aaa2793317490bb4854f269331fc3124cc2834133a1dcc944cc30043ef217790fac822e42c8137198600824443fc21640958cc202419913319859e8596c3cb61df305f9830ac2c763a18948cc2cf42d16098b0ef987fcc18561e3b1d0cc29e42cf2176305b185a0c583315fd0ede4d066123a0b5d0e9e4e0663aba28198eee854ca6033098b1af448066100209c90aad82d6c3eb616f30ef987fcc19161d4b0bf98d7a63e6208b1062885944529131e9840082cf415e6155b055d8aaa414761df30615859e414f217990fcc8260471d309390ede4a3a618b61e5b0b7982fcc2ab60abb0b1d8eda67e922aa895b4c24743a7933698ae885b14120a0d05052a85f624ad315290eb887d2252d308dd0a994c5a62b921619048c826a25cd30c010ee087f0474d30b050eda8241264d30b590fbc489a610763c698bb182d8c1a46172310344e1a62de6155b055d8aaa240d30b3d0ae985e8c3f4627a98ede8eea62a66) (ReplayFast.packedGroup 6 0x1d6b0bb58f7f613e60bf30f6d858ec1146176294fec31a4116931fd8b8e8985412a53efd8af58316c189a26fd8616874f275fb08a104c04abf619121548997ec2b1c5f320cc89e7ecf12410012cfd8b798252a69fb15f504c0493f6615a24409c7ec7b242d9217f1107ec56242c813f7d92aa82cf25efb0c110af0859024efb0b491dbec74f456fb22490b254cdf63a921f490472832225afb0c0112d68f41472fb0a110ef08590262fb0b65050a8553c16e208249b3ec20343c59267d9c3e8300274fb1dd3063d825ec14f6157b0af38285c74ea08d29c3ec584417c21640983ec341c47ea0a7b04868589c134e0c670af38e3d2677b083504728b6f27b7b175105964b6f6100209c9041a82cf411320a990fa7820bc2a521f55058487692757b364d1fa48d7c2657b0801041a87d743b2a0b710512826ac3b5616f30ef982bcc175608cb15ae829a42aa20980999ec314c2baa17890eb24b4f61802173d046287de42ef21f390b9c8fbe27c7b09671b2a829ec19e625749d1ecdf542c4d2a3d8ae48341c130e09c70bd3826a42f121d65060e826342b1a15b89feec5724136a1dd50aea88ed413512bdd8600857242e7a1dd31eae8579c3bce0a7b0f3d8341c2e8e09c704b38205c1a2e0ac704d48cdc43ee617890b598759412ca17130f5c85ae43b8a177d0b208795413b2160906524ad762c7217090fd248d762aba2b689eaec5cf42da61ed30b898224c66e23655060b85df43cf6098d0f5c8239c2c852a5d84f78c67414f616470b738579c4f3a24410ab382d9c40bb1e7b05bd8571c118e3e9c93cec300414c63d050b6987b4c2c821713044985ed415a209a30b824c6762e8e09c71f4ec77143cc92e9d860083444102216409d4ec85642b912a9d9b8c85dec6a3a249c9e4ec774c3fce16171a6a49276513a173c9c4ec29441161289d863d85dec531a29f1053d87dec11e61d930af385d9c4929231d9b8c85dec7a0a351d8fbd85d9c4881391d8b9e8e07414321e8916d685b241126171306038241c6caa0a7b0fbd85df4102e1fe71d1a4e0762b92173d16f68224c2e2623f51b2a826a42efa1e1905f887e4c65121ec896f6c57245b5a1e750f0c8e73253db1799042c8315243db17651f76c565411692eed8ec48314c13aa0b390eb28271c2b8e0a7b0f3d8761c2ace28ad11464a3b63b0e1f871ffa829ec16f60893040b85f9c55e12b6d8b9e831ec12f6177b053d855ec3ef615e7050b85d9c66e228ad0f698a63413a61d931c4a4a9b6791a177b1e8287dec2ece28ac9a36ca2341991246d9af28579a70db0c55045a4a1b62af6306d8b83826a240db173d0ee98298c13ce0817068b85acc17261f730ec18318a5b5b31cd1cc88ef324b5b173d0ee98c2b4515a22ad053d8205c66e216b305c9886d458aa2d149156c5cf43b0e15e70fbc85b4c2eb229d49456cda042e7930ad8ee98259c3ace0a7b0abd8579c142e337113e685aca465b173d06038c73414f60bc304e189be2525b0c7b0b204c4b62c720c390f6a4f8b618021dd305318578418220b110b20831ec12f63d05053d855ec19ce15e7050b8208c66e216b3044989f3617260ad29de6c30047a0a31cd1e8448f364e9a1d2c9ee6cc04463092dcd963c820d26b9b08970b0a8565a739b09d31f92826a2639b0c070483829ec3ef608170ff38abc2759b36d90f984ab363d9232cd97cc82b1a459b16270af38585c139a33710ef687b4a519b157b0efd4c33616721d5917e84fd363a4e1f7b04234dd363f5a176c93a6cad2418753b4d8ae9820ec187616f304f982aec17761fb30a994e53618ca0be494a6c304c3b79314d840082cf43aea17750f164d936139208350ae982c542e2a08b49126c20043c5a08c10e964d136102e16b29226c20d414260b9505124c136100209c90548826443a59378d8f1c828e43da93b8d854982b4a571b083505ca82092471b16551ec6c2f143e492d8d8fc4830726b1b16ed04e98abe42b4d298d8ee9831ec12f60a7b0abd8579c142e16b319b88b9d2651b0c5310da48a36118a200c9e46c30043c2217e10b20492363bce1e7b05634a236180e0907053d87dec102e1fe71386ccdc415a53b0d84e482d443b522d709186c20042cf2087906908943619c209809c86caf642cf23cb9062c831527c1b2bd90b3c4b836180215c90538859c415920b369906c5cf4180e1e07053d82dec12ce1f870bbe8c0363e7217789006c2ce42ef13ff58b9e8761c436a0a7b0fc989be257eb0c430bbe4cfd63aa21ff891fac5cf41a0e17070f83829ec2af61f7b0af38759c2c2e2634977ac2cf43b7a16c30aad85bcc19b532f584c687e4c159a081d0fb68234a49eb1e151a424e3d6139a083d04498274c2da60cf30af68277466e93b758fb985aca56eb1f110ae74cdd611260cec91bac30045862297518408a8d24aeb17130af38274a52eb1f791ecc8581242eb21b5150a8bad25ceb171304e94d9d63d4e157b0bc34e9d6172616b2953ac24c42c81327584b38d95414f60cf30af387b4a48eb15c90ee988ed413522e3504fd877ec14f6157b040b82f9c636933b58b898234a476b1dd3068387c1c14f61f7b0af38585c636b2a950469486d63b0e35150fc34bad6180215c905c8828dc2a6e08570f0a8c2d4520234b58efd8dc542af61f391f4c4c2d62e7a1e750f5a87b4c2bce0a7b0ea38259c75220a44919ac26242d913d358b9e8774c2dc637f90f0f85b4c2e7217e7144085de25c6b31690f6887ac24c6b177d1d1accdc451292a35856885902646b0c5b11ea874f2786b2139161acaf644b313435860085cf463021dcd0ae685df43c1a1d8d0b204df5614f617a693eac5a8c2eb21f791ecc8781247ab0b3d0ae985b6c10761d63047e8c55253ab1f930bbe4c756131a177c90eacc0142a4d3ed58b9e8774c2c4e1527053d82dec12ce08170bf385df469ab16b319b88764c3da528d58b9e85df4778a2c9504b34bd5614f608169baac57243ba60a950f4a87abc6e4a17390bbc8e1e4148925558ba18550c3b7929558f3d8229a62ab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1c9d4dc200413920b3d06248dc6c3b7a1d3905fe877f41a020b0105508fa043ca63e6a9b8dc2cf43e7a1583049c8575c6a35231b8b648d424131216409a8dc33e452360af7120d4a46e100209c90b0e834742c9a16130b6082604181a1fb10638828b45fe20a250aac4906e100209c904c0854a410b20b5d06898f3ca6fd7080104e4820d4167a15d3135585c54186a3fab1135820ec1476163b1ec585bcc3be60bf3065e82bcc12961e6b059d830ac17d60a9b065d8796c2cf20a791f70857f414b20bfd0efe826041872163905508fa046cd6097305b985b543ca6093d0a9e8f9ae2a520b5d0f8e4d9ae78a63b4d0f6a875747ea62b629135c27242ba6176305b1875cc668620c31f718fb8463553fab840082724167a15d30eba82dd4117e28b30bb182d8c3ae6334310618fb8c635709f30b5d854cc3b6636ab9454824f24d570801041a82cf42ba621330519858cc17a6250b17158e6043e46083b061d828ec2c7616f304f9877cc17e61e1b061585dac2cf208b50f8c827e463d21d750bba854b25c570801059e8d72c2aea1d7505ba8235c11be0cbf0bb78a2cc2ba60b630ab98a4cc139208350ea582dac2cb608b5049e8265412ba1f5d11a54d72e13920835059e8574c6d163d8b05b1855cc6a9616790fe5830ac2de61df304a58556c16d6165b0ede822d4127a1e97046785b3c185e0a4f04ca831a412ba234b8a94855a41a323b829aa5c200413920835059e87c644b321dbd049e8556c3ab60b5b0fad87d742de609f30ef987fcc3f960c6b0ab582b2c3a9617f3053c822d42a5229ed04c087c8411420ae89ec5c2004167a083b051d85bcc3be6155b0615876f43e3216789b45c2724106a0b3d049185d8c10760c3b051d858ec2de609f30ef982fcc10360a6b0f0d830ac2ed60bcd0b3c822d417fa0c590a9687ea418a9250b840082724106a0b3d0ae988acc42e60cbd12cc8b3cc10760c3b051d858ec2de609f30ef982fcc15e60d1b18f4829ac3e360c2b05f582a6c1976176b0b3c829e4116a0a5905fe831643bfa0981062a82a8418d20ba91f40874f4127a374d0f398f3ce3ca61f1c9679c2724106a0b3d0ae985d8c16c615fd0ab9859e4127a082b0615827cc3be6099b05b5822d418d2086d066e4e5ce2d0e16470bec85c1242e7080104e4820d4167a15d313c98a58c3e320899054c85c042de616790b8585e2c12960ccb05d5820ac185609f30ef987b6c2d160b6b051d822d42ec60b630451859cc2ae61fa30efc85e54174a08b10a94828c465670889057448ace10020b3d0eba82dd4117a30b31459ca4cc147530b38bb18eccc2cf2162b0ff987fac49253b33841a8e4cc116a15f9045187b6c13e61deb12494e4ce16d629338ef982fac49252133840082cf42ba6299311a987f4c10662f530ef9857cc17160c2b05f582c6c11360a9b05ad87cec19761679053c85c647ba61d7505ba8924a7ba70801041a82cf42ba61dbd0f118296417fa0c590efe85d8c1302163b0b1c82a8417e63e810bb5822d42f660855193285bc46e9a3f53900a87c725ea708350ae982dac147608b505d985d8a46a70b3d0ae98ae4c62a61f4f0417832f46b253153859e896647dc227931e2985bcc3f96083b0b3c857f42ec53c53859e8574c2ab60abb0a998d934757a0b6b0afe8be4e3be637938615859e24f270b3d14a88a58a57270b3d0ae985d7c117e08bd1ac9c54cc52c639938b7982aea53270801059e8574c5e2631130eba82dd42ebe08bf1449854cc157616f30af58924e7d021711049f4a24e1646175d0bb189d3462992f13840082cf42ba61f190fa7820bc2cf21fcb061585bcc3be60abb051d8878a62270b3d0ae9896647dc233e30ede8248c2ec63abd041d830ec147616f304f9877cc10360abb0f0d830ac179a15330b3c85d7417fa1e2c99f1c574c2ab60b5b0b79877cc2ad6083b0f5d8d93443c73c790bb14fb8e17b6082b061d8850a4dc708010ec5856ac6c8532e3841a82e6479c7159506124b38e3cea1eb51d4e8341c160e1707053d879ec2af615e70ae387d1c46c52b6384e48cd0c72c5236386298259415a60a930ee24958e3f06177c9cb1c33a42a792963841a87f2c2ad616db041d859e4116a17630afc8228a64c70c010ae487b242d921ff105f887a242b122d009831c30042b9209670eb385d9c14f6157b0fbd8301c2e0e177b0f6485b243d12158914d1cb48c135131a38600857242e7a249d136187b242d921ff105f88590415122bc29651c5cf4180e0907053d87dec12ce08170ff38cdc43da63e89042985df256471ec90b648562442462d238af8859026a47094b16788552a72470c930bbe4a48e12ea15550b594848e180215c90f4485624135230230b204a88e3b120c53180185b24180e0a7b0ba38271c3b8a09649811c341c3e0e23f5053d87dec161a22cc9de1c555440d92bc384d48341c2e0e1f07053d855ec3ef615e70eb38585c4387337104e98224c2e2638c29361c5cf4180e090718e6829ec3ef608930b898259c71873c9d0bbe4a30e187209809861c7c84130120c385cd8216c2de60bf30fe5820ec3fb6214299a1c316c2cb61e5b0b79877cc17e61ddb0615858ec42870a7905b185a1410c5364386128289419821ef09521c5bcc15e532438b9e82fc43d920c07048388cb414f61f7b044985c4c12ce177d14568f2724f0708e9049e4ee0e2bc20c010ae4830442c820c7b04bd829ec2af608870b83826a417e22b029741c7a342c99368384bd859024d071795045a4ea0e2ac2250c9541c9bf412993283840085b042ab13c8384f987bca590716f31a41c2e6c17b9248384f985e6c17b928838b83855ec12f61d671e468dc0e515a35949381c20043a821e589581c7b4412d1330398c88910246071d991e81c202415260ca5066382b1c14f61e7b063d8281c6e321ec89b01c20d410560c2b04f9877cc14d60b6b1c364b00e3aca2fe518ce4900e10020a790ea0821e260070809054989ff27ffb0ba50bd2858e43e1127fd8ec48314c68d92bfd999e826a267fb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21cf852d8f7f43cb52ecf84f987b6c114526cf848a8eb3e553a391d1967c91043ace30630abd85c1c753924cf8ae98c43c17a608331f878dd3c629e1fbe9ba7c2724106a15d30ed985ecc2ec6163b11f282fcc2ed61e5b1cb1822d2629f0801041a82cf42ba61d3d19328316c2cb6095b12cc85d8c16c616f30ef987fcc10c20bb30f118768c15e6155b061587dac116a1dbd05aa85a0c2f46240304c085884122a0c010ae485cf42d8a0d190ae882eb46c1238db04fd829c414f624e70ea387a641332164504a74823e515209c89f87c20d42ba61fe91387cf6a447ca094b0aa585d8c2de609f30ed98316c2f360bdd0b1e4c43e106a15d3189b8803c10323b251ed48252c169616f30ff987a6c18b615bb066e854cc601f15730b1e4803e13920835059e8574c76ee16f30fe5855ac3d360c5b0b6d820ec3a7a153d0bb182d8c19ba08a30ab9831a43e7a15fd0a99822d410f216bb0b42827cc17b608629c7bc5b141a3215d105d68d8242d5a29550afd49dde14f609a69dbbc2724106a15d30b8585e2c12960ccb0ee582aac1756155b055d854cc7f6e34570a9e8296c3cb6095b04f982fcc3fe6099b0b1d87dac19ba0b6306348a9627f6f080104e4820d4167a15d30e9e8c99414b6165b04ad896645ece176305b1827cc3be61ff30ab9859cc3ae61fa305d1856ac14d61e0b061587dac3b7a08b50afe87bf479fa08790f70828c43a721541169b877243b2a09c51ffe4b4de13921529062a82ba4134a1624989bc2724106a15d3058a85c542cee0ccf0fe482b7c141a2fd7045a875ac3ed609f30ff98266c12b60cdd0e9e4bf5e2fd216c50b888ef5e175a24bb1b044cf5e532e37171bab8577c5a2d35d784a687934154229d78b608260263af3a8304004875e167a0c2b057582fac782e230c9d6bc2cf43d36099b0ecd85bcc13e60bf30579820ac187615db118685d8c2bfa08a29babc27242ba61d3d0a9e8a55c3f9208331b26833743ad6395784f98266a52af09c9041a8574c4f2e16f3055d8d15c17a61db30bd98fee42ec60ce917b84d15e139208350ae9854cc53b2157305b9831a45ee20b6293cbc2cf4402e15d295cbc2aec139215d30e9e854f463ce15331af38fee2532f0801059e8574c3aea0b750baf822f4189a15eb0ef582fac2de609f30ef98252c3db6165b051d8f6a42ec631550e9e4dc5e4b320ce113734ec5e167a16db041d822ec67ca1762968bc2cf47b523b2504a58752c2de61df30fe5823ac2bd6083b0af982d6c461a17631e0bc57f43b7a168305418900c181a0c4c980bc5b04129920178fe585b6c1076176305b1876cc114615730afe854cc6d72230c9af3c33a42b662f5317248754a63cf15d30ab9879cc16c63cc90aa949b9e10020c5b12cc85bcc7ecd22e78b9e8774c2dc609e30f764939e180215d10b888e36c60822d089fb3c558443112f67862d8ee9c4b31276792208573276cf17ef0fa2823ba66cf09c9041a8574c47aa086305e9875cc53fa0cdc98b3c55cc10c52167866e85bcc3d352e6786458c544523126678b6d8228a74cf213112204a99e2ece2bf10b204899e18222cd09e33c20d415ca1f65048f4919e2de61fcb053c4a19e2e7a1dd3053185b8c3dc61fbd13d3c208c2da53ba78b7982bcc6db133a7860085b2413820cc896d3c7a24199135a786008aa746346244104b385d9c14f61f7b060385dec7a113aa7859e857f43c4616791e298b29e2de61fca9a53c200413920b3d0f8c859e43f960c2b0b79877cc1736165b1b554ac9e10020b3d0ae9876cc424e1f190a97859e42a6639930fe54849e2ba63227053c87f2c2de60abb057f854ca644f0b3d0b4185a14704e16791b6387f2a704f0b3d0afe82bfc538d202784008252c2a961d4b0b79827cc3be60c4b0fc5825ac2be6312d04c0833045eb529c7859e89ea42ba521c78ef982d6a7d8f174915be854f26d8f16f30eed8218a758f080104e4820d4167a15d3041d830ec1476163b0b79827cc3be60bf3057985e2c12961dcb0f1582aac3cd6155b059d82aec3b161f4b04e5856ac19d6099b0a9d8592c18560beb054d832ec3cb61679053c8fb843e321d990fec89d6c76762807122d8c9ec720e1f63049b8203c165e163f0edf82ffc3ffe0abd0be985e3c7a0e1dc9066a87d5419d20b691bcc833742c3e1d390eaf854f42a921fcd06628588414021fe5050e82c7413e2167f0be282e6418a62a5c9e83c27242a52312d0bd48bd6a720f080104e482cf42ba615331fdc823743aba0ce905b4854f449f6154906608d01e13e20981062c8e3a2500f09c9062489eec15fe34fb053b827dc17ee1ff706148de347b161f99062c87adc176e0c15052a820241a3216c5054983294198e0ac7053d879ec102e1fc71fb84d3ee64f624fb8400820d4167a15d30a998c7a47f7208dd0ad9875743b660cd50faa857144dc63e7b0f9e82ff43a720aa10b268d9aa7cf70b3d0ede8ca0c2b0609830b268f3ca64f7080104e4824f419d2152918968260419821f410534481ee100208b10f9887d04618527bb84e4854f43a7a0ce91bc682bfc167a3fb90bd887c5c3e6e15771ec587e6417fa0c590f5b82534176e1777052a830542b3a0d191e81492ee13f61dfb053d855ec18f60d070b038249c122a25589d9dc200413920b3d0ae982204192217170b4b8555c3eae17d7061b858dc3c6e1601068085f24145215331bc687acc3b7a1f7d0fcc857f417fa0c590efe82e5c769a0c570eae8295413e22f5b044b8346410120c1510ed8253415ae0b9d1e814876e2e7a0a1d054983294615a0cc7056385df414f61e7b0fc98205c3bce270c9c6dc2eb42e221ec905d88a3342c0d2f5b8aa4856941911275b841a8574c18660bd304b982dcc2daa0ad5046a824f42a7a3a9b122d8575c74b52e5b8ed885734731231689d2dc2cf419f23b9b0ede8560c1272291b1fcd4916e100209c90fd8821c42a921d369fcdc27242a52241b0bd48abf27737080104e482cf43e7a0bfd0efe874e43ca60b010550822842a523e8105ae85ea42a92) (ReplayFast.packedGroup 6 0x2a9ca170c760c3f061e44ae70c210c2ef96ce184aa82fc4b1c174e18ae9854cc11460abb0b7985b6ab1c316dd04b45a3861802173d26b085fa47b52094b0b7987f2c18b6083b0bb18588ca0c2086129b09d2842d3209990b6296182a6c30c010ae4829c4122a16c50ae88e36a9ac30c010ae49998410820a710b3885fdc2e227160a4b0c91044d857161848a82b24180e1e07053d82dec12ce152705d6891043b996661b7d085bcc3f960c5b041d85d8c2c465061043093184e9417c618ee98205c1a2e3b74a630c30042e7a169904cc85b141a3258618ae89a1866c120905187c857eaa0c30b3d125f859e4567e15fd1d575be861802173d04a582aece94216990f4c82664125e09c90ae4820d42ba616c5068c857442e2236093c50827ec2bf61dfb1f18829cc14f61e7b0abd855a43faa15330ea38791c2c0e1529042a824142c0a16230ada85d8c2d92163b0b4487ba417e6174f052285dac129e1755045a5d2862e2264a0aa50cbd4cce4164a18b628346477ad78a18ee985b146c12632104fd87a8cea4160a184e4820d42c763c1505f985dac3cb652c1045a59c861392083505b58566c2cb608b5049e831a419b963218ee985b146c1238f704fd82b74ea430a7b1a265548613920b3d0ae982c543e2a1677066785d7c3f92083317eb8d9342ad61d6b19fe85bcc13e6155b1d5e87bf42d8a0d190ae889b8c1a3e0809060a8e36af84309c9059e85cf42ba63bff202085cfcc582176305b187efc19c226e718eb82bcc3de615f30b79827cc3be6158b04d5855ac2db6179b0ea587aecbd820b150f8a859dc199e1fdf0fe4820cc6c9a1ef1045185fa4122a30630fbe87bf464c6177d051287e4c1a3e0a93144657b062ba63da922c09db062ba615333360c2724106a15d30eb9855cc116a32152960c31a4127962c184008300410760c3b051d85bcc13e61df3057982aac2ab60abb0ad58236c18560a9b065d8c75c15be15cf0fbb85b141a3215d12420965043b321d4104c0858848a8216410ff885c34144208fb067d829ec3cf60d070afd89b928a830c7b184a825eab2830801059e821e479fa09810aa082d04d48250410ede878e42b8a0c5f15c685f94f483089f040487b22d4830b3d0ae9854ccd88244410ede8c98c3c726440b620c7c743ca632630b49991062fca0c5ea220c7c7410263263060a8227a90830c07188a8581aa0831e231a3c85ff280830801059e8574cd3021d7505ba85d7c117a093f1f40857ac3bd60beb0b79827cc3be6094b05cd87b6c2cb60a3b1ed485d8c1146458185e9876cc4b3e2f52b4c0c2cf42ba62599268085d8c16c662810f9e892fc2d0616f3053c8252c1736082b04f987b6c114608331ed48c3fac50309c9041a82cf42ba62b3f1d57857f43dfa16790fe5820ac2de609f30bc58252c17560b3b0ad58266c54fe17e90ff4820643c6a1d351ed48ac843e2a1fdf0b1983474184a1e93068f8fff4122a300305cf53406106a083b051d858ec2de61df305f982bcc12960c2b05f585dac2cf20a79230087fa410322b211fb78c5fc7b1546019b269a8044efe1fbeb500c2004167a0b030ac1824e43c720a3904c0821642d823e811db38573c18be089f068c857442fca08090f648301c140e0a7b0f3d8259c3c8e399e9dffc2004167a08611cff8aefc199e1ecf177f8573a73ff0801059e859dc3aee1f77177fc96644efe1f3d1f9f892fc2de60af305cd8c3fc14761df3061582fac4add30ff859e8574c2ec60b63135f8d7ba4eff0b3d159f8eabc75ae317f0bb18a9fc2bfa3da90b3c8a5fe594e094a98bfc20ec147616f30ef982bcc18560beb14374a9fe13920835059e8574c2ec60b630afe8ea9c2cf215730eb9830ac127a1df3066e82dac53f92bbf840082cf46d7e1d7505ba85d7c2d7a093f1f40857ac2de6094b1ed48dfaa6d7f2599169f49afe3b660ba30b41824f414f20c2b0ef98823c5ea524bf859e87f2c107630bf853c85a0c16c53f3f859e8f6a4764a094b0b418919a567f08350ae982f4c10663fde969fc3004106a15d30b62857442bc20c110b20831ec12f6177b053d855ec3ef616870b238331c148e17671d8f82f4c1066225f1fefcc37c2ec6083b061d828ec2de609f30ef982bcc12961dcb0555879ac1a36155b059d82aec3b161f4b04e587c6c18560beb054d832ec7b521679053c8f74c186a34fa986fc20d4167a15d30f1182ecc3b661dbd0aad8756c16b61f5b0b79827cc3be61ff30ba587f2c2ad6096b0ea585fcc2cf20a791ed48c97e64f608b4912fc20d4167a15d305818e67c2ec60b6305d9876cc2d060a790fe5830ac2de61df304a582e6c16d63da9045a8967e411e093c9ccfc2004167a173d041d828ec2de61df30579830ac17d61679053c876642b06093904c0821642d823e81044f829fc14aa177d0b5185c12763f0801059e8dbbc5fde083b051d85bcc3be60af3061582fac2cf20a790ecc8807c755e1583049c8260410b216c11f408227c10120a55060a82a4c1949201f859e87cf46fd52fef859e8574c2ec60b631af787cf4754e16330eb98942a6bdf15d319fe8eabc1146364d05d185b6c5ddf39930a994dbbe106a0b3d0ff4820647cde3aaf1fb785d8c16c608a30b4187b6c14f220ef84f9820aa7edf0801059e820ec147616f30ef982bcc12960c2b05f58ac844adf230d053c8560c127229d71f404f9be167a1f3d0fbe881bc10760a3b0b79877cc15e6094b061582fac5642286f91868fcbc14f1206f84e482cf42e7a15d30ee985d8c16c616230afe8cda42cf20a230b7c87f2c3e0a16f304a58776c2a521633043149abe12aa09a89d57c2cf43b7a3d8b0aad85d8c2de626669a57c5cf42efa3e2d0b518200c2aaa36149f97c2004167a0a5905fe8972413012b2f8ae4854c42faa09a904aa825d26a5f09c90b9e8574c5b9e1f9d042e828bc117e1eff0fe9858f44b32371710e78218410fe1f7d0b6283464175a36090506827ec3bf60a7b0abd8259c124e177d0ee685e0c2d992dcf99eb8933c3aee1ecf0f5f89b3c127d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61c98ae9859cc14620ba519595bb26180215c90b9e87dd411ea0cd705bb854fc167e15af04e687b14175a2fc10b138274466116cc98aad82d6c2de61df3062d8752c5ac978c98bfb85edc5c1a0c070483829ec3ef6096727d85fd26167a17031dbc5bd2617ca08b4a7a4c2cf411fa16fd0bfc59d2610020b3d0f8c832643c023e50a5a4c5c8c3f657349840082724167a16810f4087ec410e21dbd05a4894942ab56549853d82dec18f61f87144c5a5262e462dcca4a4c2e743c1d714985ce874daa29309fb0efd829ec2af60c7b04b385e1c5a7976498f5d93d42ac931e23060987eca8c93300d146a5e9263ba61d870bc3829ec2af6081704138cdc452457c49859e8574c2ec60b630ed98788c13661d3d0ede8596c19061df33b845c126db127789041d858ec64ca16f305f987d74a6a177898ae985d8c16c609232fc882e8c2a660abb0f5d85bcc3be6093b045d82d6c4e216d898ae982f4c164627650bb15962613920b3d0ae9828ec2c76326511f2877cc17e615b3065d8796c2ca6153d0ac9823a42f46098305c25ea26139215d30f4d8316c10761d3d0a9e85d8c16c61db30ab9833742a661dc9124185aea89130a9d064b5e226167a15d30aad82aec9ea22aa90a998596c439e16730ef987bf4ee130cbb0b2955c261076163b0b7982fcc3cb626b8b584c2cf42ba658d10a9e974244d7143098ece826742d1d5d098b79857ac1076094d0f2682d8c3bea0a830ab98a71ad2131e9d0b4e85a3ae2131d3d19328316c14b6165b0bb182d8c2de609f30ef98346c2ab60abb067587c6c17d61fad040082cf42ba62c1139f8876f4174615330591826cc12da1d6d056087fd2d013080104e4821443b5209810b9087522ffe309c90ae9855cc11d20bdcbbf8c5bcc2bd6083b0f268253416c60a830efa97e42e7e30b3d04fe87bf412d943f184008752415d209f10500828c2ebe3080104e48574cf5e20bd30ed9823742ec60c3b051d88f9413e61df30bb48762c2c960beb0ea482534158209f0bd78c2004139278f1041d828ec2de61df30bc58a7642c960beb0ee485ea43c9a1d49065083222f1e309c90ae982d8cc8a215730a9982aec2d7616f304f987a6c2f360cdd0ee482f72cee31dd304e38205c55120964b5b8c30042b9208410620829c42ce21e7104b887ca411520ca90bfb8303c3b026ab10e9e82574193a6170b8b8c253413fa1762b0b8c20d4d8e216e504f285edc2d6e6a7114568259c14f609a7054985bb2d4e37c710549971c43e4a337117aa8331af8e317b52e38c2a4c6b196c71859b98ec41a320cc906038281c120e0a7b0f3d87dec12ce1e87056391ec4f5624fb10bdb5bec6c6a21f78a7d8c5cf4639a57b18f898324c718547b1841a8a2b42d6e3d21057285edc152608a4b1d8c346419920c0705038241c14f61e7b0fbd8259c158e41b1041a8a2b42d6e0ae50bdb82954bb2141b18b9e9eac42f6e0a550f9282c942db2177d0f898f272f56308350bb297742d5630b3d062d8596c3cb62e990b79877cc17e609b70aad82aec17d6163b0bb182d8c9e620b230f11833dc3b7a17a32328876dc3eee1f453e9853cc6167a15d30a9987e8c17461db72fc887d14124609fd067b825343eee7d31864e954c4166e4d318ae88346471b55531841a85b9413ca17b70b5b829543f864230b898c2aec68ad5131859e8ae5c2de6083b045d85d8c16c61d530aa987bf419065f90bd18c2a0c3c995a31841a8574c15763545056a854cac4631d590592508c6106a173d047285b9413ca08770bdb85adc3ab20b25066382b1c2d8e0a7b0f3d855ec188e0967040b82e1c3f8e1de704a38cdc448921579065c82ce42efa16f906498581419a60cb136e85774659460876b6e8c299412e94dd185768283419ed55d184d38569c14f61e7b040b8779c93a333710f698274c11266c50a0e8c780cd8a17ed184e48574c10d2162d3a285db462ba60bd31ba759b462e820980a368c27246f322058ad68c27242ba61d3d0a9e8757416ba29d90b798322c10761f31326882d8aa9a31f131b2a5934611d215731a91854a2b1a30c5b0b2d8796c2de61df305f98556c17d6163b11085bd463c062bf4a7a8c574c3a7a2c590a9e59d461076163b193285bcc17e61d5d05ae94d463cb622b8b1a8c23641972177cbea8c20041392201930a88aaa415761ebb0add85bcc3be61ff30645857cc169635e8b0a8c20041392083b0f1d85bcc3fe60af304a58c062cca336210f2651946167a15d30bb182d8c17460a830a99879343b660beb1124874f2d8a3173d1f1e8a752e8a31db3066e551462ec22278b228c2cf42ba6176305b18d59416465f9105d182a0c2a6639931f7e57e46167a15d30ede8a71c2ab61573149251e462e7a0b870ef3855e413a61ed306218e252c7230bb92a4850e462f6e0a930f765764615261f24b6c8c3004122a249d17be9db82cb2309230591892a2f3230801059e820ec147616f30ef982bcc2ab60c2b05f58c75c14f2317f0ede824e42b0609810afa8fa02d5233cfd04c052a46479a1762b948c5d8c4e9a152cb148c2004139221551d66822c4713a1e5114a4552463f9a0a9d2b708790c15860cc30fa18750c19fe0d19398850246b62209c8bf88c341c2e0e1f07053d855ec3ef615e70eb38585cfdc15b11847487f4466ce093cb988dd444180215c90420829c42ce20915136183322ea230835059e8574cfbc2641124f082b7c127e087f0ede82454723a155b0ead82d6c10c216f304f9877cc4b32156b064d87a6c2f361ebb0f8e874f42a7a32353770833742ae6208f0bd9822d2c82309c9041a82cf42ba60ccf0f67828bc3b7a155b05ad85bcc3be6156b064d87a6c18b61d4b0f5d87c743a7a153d377083374a7c315290bd9833a411697de1841a82cf43fd2081938f092784199e1ecf0517876f447b23da8a4f0d8b84edc171e1859e824fc564223d90ede5fb862e7a091510e15bb8647aa08dd3b605db86122a31a2ab70cd4bc3efe7c21050695484d1c21d770f679d282a5c308611bf558b86122a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b0af985aac116a2bd90ae29dae4144a0c590b0959be62a921ea5045a5ebe618fe1fc304375abe6eef20ca4a57cc5b4c2bce0a7b06838271c135215d51e925b3e6180215c90b9e823d415ea0cd705bb87c7c10be0a93062985b4c2bce0a7b068385e9c13521789040e5dde62c121640abbcc328c6c296779860085cf42d321e990ba78ca3416f1737985f582532a6f315c9068382a1c17d209a8aebcc795418e56d798ae48341c138e09a90aea875928af31d870fc3829ec16f608170bf38cdc419a561798b92892342da57e799e6c831eabcf30b3d0eb185c0c2ec576799641820eaacf316f90f02599e6100209810aac822843f716a798400828043d820c890bdc82e9284f30bcd04965f1e6106a15d30a998584c11aa15c50512591e62ec60b632f609dee43eba093ca43cc574c3a7a153d046e8d16280f3171d1ff09f124a2616fb986348a9647f7177b98ae9855cc17b967b9addc820d28f730ab71e828ba72b77308e50b728247a977322f90f075cee62c4e1527053d82dec102e17e724e85b6e67a0a267ca6dcc2004139208350ae9830d42f661533066e87774b1721d692d5c8552283736b693d9c82b0c3f7d6eb98551831ca9d731dad0f985dae63f7239d9041259ae65eb60981042c87ee2b57352b90fe287dc461861fb8a95cc200413e20c550500833043e4633f5051882a143ac564b98b69830746faa15e6ac5cc2004106a15d3045a82ba42f660d090584854cc1302099314f685dcc3f7220690e9c5ece6b3325be8ad9cc76cc53b16b3984e487cc41162680904348edf286731d690be899b443a916d3984e38571cea730a7b0f3d8579c182e26f0bc9cd5d64b3b26039062d8296c2cb61e5b0b79827cc3be60bf3057985bac2ab61d8b0b2582fac3d161f310458960e484721f4f1fbe508e6100209c9041a854a4d0321d691f63875242dca174104f8560e6100209c90fe49eb642e026808b01cc20041392153d0e9e99f643f927ad90b809a7a2cfb309c90ae998f643e9e16290b198fdf449061d5ab1ecc27242a5208e90f988322c1516168b0b79827cc3be6178b226c567661296154b0b79827cc19161e9b062d820ec2f361f310458854f43a7a7ed13ff88758af5b309c90ee49e3642a7a1d3d0434822c419160a8b0b4585bcc13e61df30bc58252c89b316eb2acc5e36613920835062d8596c3cb616f30ef982fcc2f16164b0f45822c43b52337cabacc200413920835059e90e643e320899064c87d3c3c021701282c8316c14b6165b0f2d85bcc13e61df305f985e2c12960bab0b7582cec157617bb068582cac2c960beb0f4587cc411626a590ee485dc466f96a5984e4820d42ba6152919de823a43ed21d6904c98fb1c3d1a0935052687bd419a269490bfc854cc2cc61772a82cc27242ba6153d1a0c89ae42de60c8b0f98823a42a52154b1a91827cc2ae60b730f85822ac130a1630a1ccc27242ba669e90b14858cc45e23f7caaccc762c19d6164b05f59c862b33361990597858fc3ffe75e90537586669d3216970aab830dcebd21596a74cdea64163208cf0f179d7a4109d7a99be4c829fc2b9e16df3a8c876baa5331e3d045a85ecc19b97c99841a856b42e861543058e997a4fe321f37053b82fdc156e734905b285b9488d24f2905db5fc66106a45193e8c83454199e175f0fef8fdf488d21e150aad93ca42de60d1f0ab585b946c997d19b28c87b3c11be1ebf3a8cd11a4aa331e1515b659466d2323f7ca28cc5abc135e6269348cc556c3ab60b5b366485bcc13e61df30ac58312c11d615eb062d87e2c3dd61d4b0f5d874f4cfd27219840082724106a68190ee487d742f5228790ea48239419120a0106508303414996819840082724106a15290bb485d243a9216e504f88280415821e8d052659fa6139215d31a0c8b562b7d37de90f57831bc3c1e0c4f048a8f414f7517de985888583c171e088f3af4d11a43c2a3d04b2f4c22fc10fe3ee110a48fdf2d3d3080104e48574c5af23f7d0aad8756c16b61f5b100c85bcc13e61df30ff98322c3d360c5b0b6d820ec2f360bdb0ea585fcc11627f690ee4823a42fa21fd10a9e824f41302161d3f688e27419ba1d6305e98218afed309c90ae9854a410d21e51049e9ffc417ba1d6305e98228ad6d308350ff48206418327c692b34935a42f1e0b110537535a6139269690b5787ebc2b2e0ab719ec989a2d2d3516930b482c443a6d516985888225ac2d3466905ad877cc3a960b110f878563c7b515669842782c44141d46698400989a445f23f7d048087c0479c20c8eb134c76bc135e3f7cbe34c7d0c3a860ac30b3f82b5c139e177738f0511a672fa0c00bc34c5b4c2bce0a7b063d899f2e0d31d5d3584541a62b92083d3bd4501a614aa1d590b9257ea62e9228790bb4854a2ef53088d067687bb43cd209dcbdd4cbdf418015ba99d4e948a2d7537aa90b9e52ea61802173d2ad49eca466e20cf3040b8d95414f61d8734e4556a61802173d0af39df242fcd59a98b9e879d414ea3a9d068385c1c14f6157b0ec38579c3ace1f790bbc87b4cdea209d2bd54d32a43cea3a9d068385c1c3e0e0a7b0abd87dec2bce1d673414532a6fc5233712614968a42e7a0c070af3948a413a617070f838324c3e26157b0fbd8759c71854f2984bd8ec249851572999b89cca2ce5309d31f928ea72f65309d32a6892ca2d653177b0b2052ca69052173cb994c774c3da609d305c987c4c2d655d2998318f41482520c0704838c73414f61f7b040b87f9c66e21ed305c987e4c70094129959183002fc530817050b8585c14f6157b0fbd8301c12f61f072914568a614f60d0704b39c724a4530c010ae485b243d9217f10ef888b629853173d063d85dec14f61f7b0af385d9cd05357b104e9520a63da609d30fc98e48ac0530c010b9e96f24f7920c070f039df2614f60b7b04b387e1cd3917bc99c7e83002b793173d063d85dec14f61f7b06038761c2bce17670f6487de411b21d250bbe87e4c2da579c9917c85c443b5d69c98fbc8cfc42ef171c9848387dec9f61) (ReplayFast.packedGroup 6 0xa7f0f3f88214493a28ed1f1e95d92966b4aa5067f934d43e2243358627856bc2d6e1d9736dc534d6f26a753585d78313c2b5e73b926ca5e4d6531a3e3d204a99de451da73b92ae89a0543bae576526ca8297a9c6b09c9041a9ba1457b242d5049e825742f520c690fae997542de609ab0ab5820ec127666c1045a82d8c3ac63f490fa18588c16b6175b0ef982fcc3d761eab3e3c92a9419fe7bd4a7eac775cdb7177d586008572414e2097126e85ef563ba6165f054f8314c152616d30af38779c14f61e7b040b8245c2d6633712ebc597563b96155b1fa48f2e4a3aa49d5b05082d54eda951d58ae982d8cadaa1fa30eb982e8c3a723a08bb6aceb1cc14156d5859e8574c16c617630eb98d7bcce4215fd0ef9830ac79f942d5840082724106a15d305b9855ccb6aa16f3062587b2c3f96156b041d822d416c60ba90eca85e547e921f430aa48756cccf209f3050087e2c19115b55840082724106a178b0aad8fd2416c60a3b0b1d877cc17e6164b061585dac14f208b505d48552411420c88b8aac2004106a0b3d0b8e8779490aa0b190f8c822643d2e08b70b67878bc3a5e1e010b8082d3c139e74550661821e463ce0c2b1124854f2e8ab084f38ca87c443a7a75950fae936543b9d485584e4820d42ba667950a9e874f4a2620b7306348ff84699208b4b3cac574c18b6165b0f2d85bcc3be60bf30aad832ec2c763fe10aa9859cc16c54d9585d68cee2eb2b16270e93829ec3ef60c7b04b38211cbe29499584f08a1e2e32b0c5b0b2d85bcc3be6178b0f058592c191209e10ba455a56198608790fe5830ac2de61df30b2d8ae5ae52b7c490a9954a56173677b8b14ac2eb4141a15d10ee68bf04992b2cd90b135d256106a15d30b8e8779447ca1d3d203c8237477517095852992a9415fe7b14a04ac3004f42a173caf8ac30042e7a1ec5122495c562ef20cb9045c8fbe2f62b0cff268a56c56152616d3258ac579cca9217e6a98ac57242ef21d87053d974561a0e09c715fe53456180208350b9e8f8f4ec2a0b190f4c85664132e0cb70ba78314cb98a1d4f0b729d2949c2b2b7533bc5d8561802173d3d3297054f42b1f75047a854fc10be308504e68314c2c4e35150a93570567a0a28ed39dc957443bae681510429ef94aeca0b4eb40ac30042b92173d0538825c43eee08771b7c87b142ef20cb90bbe8224c121a1eecbdf2c3004106a15d3104295d9418be1ec5122485de497521d9933dc8247c16e21d953c72854cc3d667ee53b729b144121a0cd9329282732fdcb1de330728789442a20a5abb72c57243ba616d314528b5f42bce1de705f3829ec3cf6157b06838205c178e082704d48cdc42d661d550fea825d2f1cb0abb0f5d85bcc3be609ab0b558a992c1cb1de30b89990143c4a15dd04d58b794127957658b9e8314c7fba43650b6987b4c112616750bbe832e42ef143658600857242e7a15e70ef3829ec3cf60d070ba38271c158e09a90bc48ccf412ca08b9065c877142c82177d0549956a42c1209d90eda83292f4cb08352932971943d2e7c650ecb54996106a16cf0ad79f19613ca74a4ae32c20d47a0a73b922329d29413ca17aea232c2004139215c9041a82cf42ba61dd30f8c83264116e0b4f04e78314c4cfa53851fee8579c17ce0a7b0abd8341c2e8e09c7040b8209c1352316919b885e24667a09650ee29ea942bba17dd0b5987acc3caa153304ba82aec2d8a16f30527874ac18b6179505fc821a412797aa5bffc8a8f4188a5378a552c57242e7a1dd30b7187b8c2bc61537060792be416bd74a5860085724107a54c53362821b4d9f25d250538825c42fee16b70fbb85edc10ee55d1374282a4c18a62bd90f7685bb42da6612505068779c3d661e7b053382772ba4b17af37428af644b320cff2292594963f421640a292cf4147c7a73b92ae89f0142cbe1dd73512584962ba61533055d87aec2de61df3041d82d6c7e9224bf0bb18ea9c538d6a258ae48ff74844a089f133e95e12844b0c010ae485cf43ba60a930b698579c3bce0a7b0f3d8341c150e098704e38205c158e1f67048b826a466e21789199e99714c9721fa10521859042efa15b90f868582413b209ed06818329410e60bb52e028311417d165c58ee9857742fba093d0b598257411ba3fb90f2a831cc2de61623041d979e42ec61f4314e359b161802173d0f4c85664132e0cb704978753c2e9e0c532e625f316786a3418ae62cff7415261e65123685b4aa98b0c01041a85cf42f8a0b710eca9c914ce8a1e990acc8265c196e092f0ba78314c7fba6d390f3259d162b924445062f876bc2a7e16d70fbb829fc18a64df937428f8f47fba08dd15ec89664127a15dd33c2857242e7a16d30f698224c2f6a16750f3a8cdc42efa23f51ff28305c13521e7b0bc48ccf43f4e0a43060e5c9162ba63419062d8296c2de609f3055582aec2b5615c51226854ca888b15c9043694614155e0c6f0b5b8765c2b5e0c5325828f8f4e772267d1fee95e16a70a67858af3829ec1a0e174704e3826a43b8a3d24a9c2c57242e7a16d30f698224c66e2177d11fa8305c131a09a90f3d827342f121fa70fb682072a30b4df90f5982374d90a2bd93742c2bcc3de615f30bf985bcc13e61df30ff9855ac18b6083b0bcd8752c3d761f5b1fa4991e2d90b0c010ae489664127a15dd204296c142ce209710bfb821dc18a647050ff6502161802173d047a82bd4137e085f062982fb48e0b17a73a9c87e9ab60b1dd7067f9c412960b15c9063d859ec12f61d7b053d879ec2af60b7b0af38571c2e0e08c70f69826a43b8a09b51e925c4167c7a73b91e829f014ac0a0a7b0af385b4c4cfa6404ab02c57243ba60d070ba38271c102e09a90ee285acc3faa3d250b2f5f01618a6165eae02c5b4c2bce0a7b040b8cdc4f8c164058b9e8224cd8a2177d04c68f274139a1f7b0fb68219c17d97ff98ae485cf418a62bdd151e829ec2bce16d30f698224c66e223f50bbe8305c1352098d0f3d85e243f4e0c1ca6fcc20d42ba61533055d87aec2de61df30fe5826ac2ad6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177d0b628574412ce0a7b0b23858141a0a1d990b118cca2c73b7d9d0f9f9bc72fb3b0be10b0887d343e7e1fcf38ce55676106a16051d3482654196a1623287a85d8ae33b0c010ae485cf43ba616410b3d825ec2ef61e7b0abd87dec3f4e17070bb3826a4f93a1ee304f182fb413d2081cbe4ec5cf419fe177cb64ec5cf4167e177f0ebf82f3cde3a177d1018899f2d13b0bad0b668589c124e0a7b0abd8341c3bf622e4b78ec7f3ce43a0bad238e85b1415dd471d8b7f830042b92173d067f85df412ce1d670bb39c47414f6157b0fbd875343c1a09fb0b1385c1c2ef62e5b1ea085902e23b0c0104b38759c2ece0a7b0abd87dec13f616270b8385dec2d9a31690ac682ec4943b16d10b205c876b83a097ea90ec57542f122362a10ed74542b917c1d850685dfab83b1f5d32a6824f485aa0bdd18899d5341735781db29682d943f6a0875063a856d4fcda0861052987854142a1fe5064e9cfb42f5d67ed8b9e82634169a177d044992fb64c9208d2b9f6c2004106a0b3d0ae999bb4137a08e3067182b8c2b3e1d5f05b887654144a09ab0ad585bcc13e60af30bc582eac1496082b0eb58ad74cd7208b4b376c20d4167a5bad12cc9f314dd0a5f6d0a9f831fc2dae1f770f3f906e418be3cb932a6927d416c6176331a6824f411ba61251af7823542bfa2f93339057db617c21611047f8777c1802173d0f9f85bdc3bae16ff0fe7833fc2cbe16412c56831ec2ef60bad0506829ec3ef616270f0b85d9c159a098d0bbe8224caef23a7cb0b6c57442d460cacbf36c7efc113a0801059e93eb42e3a4a6d0f8c822642a5e56952e36529b6167a15d321668238c19c60c333316571b610020835059e87c6415321e010b808213c102a154f05b887654104a15ab04f98582c14960a5b24ca53eb6a15a7bad23d655eb63c2a084eb3d6c785410dd47ad8f0a85ebaf75b66ad2dd6c2004106a0b3d0f8c8226415321ebd050a87f942a9e0b4f0eca8c5f4135615ab0b79827cc17560b3b0415875ac14b61fb9045a823547f721e930e9e879243f4966adbe629ba1457b225990f9f94ab4e55b1fe50b2f54ab62dee1ddf0fe7823fc142a74ad26ca962b2e95b09270abd877ec52026d2d2c56c20d4153e097f0eca95bd2a15b0b3d0ae9826f411c60ce30571824dc101e0b2f0b1f876fc17fe1e15050a87f9414de159f0eaf8caf416fe4d953696c2834175a3c390b688bf02ca5b0835387a82a9411ca0aff3516524b61712158d325c82734121a6c50bf16c30042e7a24490bbc9d8b62eb20b591ef8598b62e3a095318fe8b20c11756a2d864e9ed342f9e0cff060085cf4d05a1f75047a8337c2a7e16bf05df856bce29a308504e65a0b6df9a402d3816c573c18fe16df3566500b63e22086f0f579e9d2df9b1ddf047f87f3c2dfe16f7041a87efc3bae17af1e829cee47c7a28ed0f629e9345a7a177925d487d743fde1fd9054f85d5416e21d95045a855ac3ad61f6b0b79827cc3fe61e2b0f9582e6c3e96095b05349cb3416a22d44b566db2d4f4ea1daeb966c7e8cef723fb9049e50b362ba6171d34668316ccf2a16f31fdc88f942ab60abb17029ca52d19b15d30b8e965d4e92950cda6ca82eb42c4e0927053d855ec1a0e1dfb18b482ec42da23c38bda6c5f3cf98a6e8515ec89664aa9a1fbeb1a6c574cef72157305cd9849461be754d8b79892faaa9b1ddf3ca6595363eba520d049e5e536d31a08ff067f87f3ca299714db0068774aa29b5a4d3d268549c16f617e73b2687cfce771764d8b9e8774c2dc61ee30b695e9369b2a097ead26c3004139208350b9e87d74127a15dd29068fd243e86155b0ead82d6c2de609f30ef98312c3d961fcb0b0d953d42f360c1b0fd482ea43b2a179505ee82f342a920a73049682424ccf216f50f2085bfc9b1a08f5057a85fb4747a09cca6c6c3004531a55d139dc96834139a1dd71f1c5a6362b92173d0ee982f84b11a0c5d052e85974106e1df70b1785afc13fe17ff0b94899f418f6167b0bbd829ec3cf61f7b04d38201c3f4e1767042485fb4131a0b4d19ba85df2b11b09c9041a8574c981a1f5d049e948347e921f430aad8756c2eb616f304f982fcc10160c4b0f6587f2ca9ea1f8b0bd587aac186a1fa905d4876542f2a08550aa482714c24a66790f399a9e42dea0cff0fe787cfc2e7a1dd3230685b8c3dc6153706079e1a28c1b55d127ea96836180215c90538825c48721520d8ae9927d42ec60b630591855ccc2494c0d867f830042e7a1dd33dfa87dd411ea0bbf059f82eb4159a600d8b138549c14f60b7b040b85f9c66e21ed304e982e4c55297bf58600857242e7a1dd70b7f967d47c7a08410538825c419ee55d139dc82eb4141a45f58566903d43dd959f58b7f87f3cdb7149f58400828ec3be60c2b053c8f8343c7216391ec582964130156f5841a82cf42ba61f5d049e953d42de6155b1a418fd2417a608d51e5c8e8246d161e390ede553d6106a15d30ab5822d416e6612505919fdd2e1eb0c9d22ba543d62c763ac71bb8503d6112631d4bfbac20ec2ec61d631fa49ddd6796277b8abbac298c2afe0bad26ca828342c4e1e27053d879ec1a0e08a70ad387b9c115a1f2d19ba8c7942b4565758b6f9a6d28aeb1ddf047f9a5d2b2eb0bd3242a5a5d6106a15d3384a830cc14e60bd338aa85f3cc8ea09e50b729a6d4d4ea1f113d3ac59bc18de4334b53adc9d4cb694a758bdd9fd22e4eb173d04be855f4146e17f70aaf831bc133e0c530f6296c52c8eb4eb5062d8796c12b616f305f987fcc15e6155b055d858ec3ed62c35041a85cf43ba669b532da8308c14460a370bfb8557c18de24590f888ade4a62a0a1f0fec82b544d065a30b2dad2a94b36a15af295a566d6812a52b4b4dac317c3b5e15cf0a9f85b5c3eee0a7f0f3f88214d1694eb59a0c938d4c16a1f5d049e85774816a0cff255290214a56b298d1f1e932d4866a2b75365acdbe441094cb58bd799de451da55d10eeb9a054aeca165eb45ac314c7a0a327510da97c52c16b4b35205ac317c3b5e15cf0a9f85b5c3eee) (ReplayFast.packedGroup 6 0xa3b0b1d8c9943be60bf304ae82fac3cb6153d0aee95a8c129a1e4d0b7a83234ef460a3736d18267aef474dfd36d18f19c18a61d89068c830742f4e1fa7053d879ec180e167b3dd485b22db470a930404827b4134e15a7053d879ec18f60d0705038ea74a3477ba90f645868e10020b3d124882a0c15421dbd05fe831e2ad470a7f3efe59a8e2ba60b630bb19b28c2ab60b5b366485bcc3be61573062d87aec6ef16ca384369528c14fe68a2aa51de28cc9471d3d2c11854f2f1470c5b1cc99108ad14716d73c815228e3aae1fdf22915428ef646371935d48910412ce1d67053d855ec180e17071d4e98ef2f647177b1a8e93ca2d6470b3d1b26855ac16d6176b0b79877cc17e6155b1e29830ac2c7630bf0ede5148e759e0adf3f118d9342ad60b6b0b79877cc15e6797cbf11c20d415ca1f65068f9840c173d5623bbba8b042cc47083521e19708c3e1e09e51b26855ac16d616f30ef982bcca2f95c23841a9d08c13ca098eba11c96643a7a70230a9e5108e167a76fd34c15608e2ba617630ed99e3c2e04715d33b6898494aefa29d8bfe1def0c13da0a090b04826a4843a16410f50924b2f7870c010b9e824341a1a177d0b2082e345b1943c3841a8563c7dc209e512cc5370e139208350ee487f24105215a9307e82d9413ca0ae50fb29adc4193a570329a18263add870967040b8910455e156c38ae48331c2bce0ad30b69826d42f6a1675271e8ff94194a09a90ecc8ccf43fb20c78ba61c30042b921e7505da82b4c2bce1de7053d879ec18f60d070bd390874158e09a90fec85e242dd20c79060e876643f426af8b5a1c2b4c2da60cf3127e54d0e2b921dd338a18317414ba165d04af87a7c18a61d890ff682a4c101217a713bb85bb2e287173d0ee99c10c3afa0b7d0b7187b8c13c615e30559854dc3b3e0b5f2a219210cf0861d890f3f9890e10120cc906038c12414f6158d0bd382072a8871e751d4e8fc9415a57843aec182cf2b087231d19679aea290870b5d38845c10e2b921dd304369b80cc7060c95054a85a542f3e5783858f82a4c10121f250663829ec138e738386298762412c96383859e93a0cfc065d83a4c18316c3cb676fd0b7982fcc2ab60abb0b1d9a60e8ca21dbca4c1c2cf43a7a153d046e9e3c447ca74030f9e9fbf29d07173d04be828dc2f7a0a7d0aaf96a0e133e0a9304049ca0e2b920a6306298762459c60cc906038781c120e0a7b05bd87dec1a0e174704e39b5e415ce1fe704d487f642da6503d063c8208c2f6a2302ab81c7f2c185616f30ef982aec2cb60a3b243c82d8aa6072a9d04049aea4488209670eb3829ec2af60c070b838ea743d9179039d678227cc2060c5ea481c335c10be1f1f3081c762459c63002bf01d37f4c7fa55fcb701c30042b92173d0b4c85664132e0acf0ba78753c1526080904528331c158e7c03853d879ec1a0e0a072abe5d00eb1fa0ba305b1830ec1476326504f9877cc3eba0b5d0675830ac17d659fd2dfe82b3c2c5e092f0b9785d3cf3fa1d4eadfec5bfc19fe7dfd066f85afcc7fb085f3cfe87c7afbfb08ff0eef957f49bfb1e573cfe8295aabfb3acf044f8317cf3fb0d191801567f610020b3d04a687934181a15830b60831e2fdfb76fd0e9e854f416ba4afcbb7ec2cf42cb61e5b0ef982fcc17d6163b38b852bf610020b3d3c78820ec147616f30ef985bac18560beb04a68793417fa3a150f46563f6167a5f910ede82d8c5c12155ab07ec574c4b321d3d0a9e82374e26261252bbec5bcc2ae63c10a3bec56a41662533cadbec91042e222990a5bec314c9c79737d841a82d54186a3ac705b18ac9c2ec56d7d9d4e8c18a9afb15a9299e5d5f660c62440aabecea741352168906645e5f618560beb0b3c829e46bae0800a8bec20042c960c2b0fa485d242cf20a7906608ebf2acfb09c906258316c79317a7d8598969f62b52781cb53ec252c2de61fcb0b3c8809c14f1427d84e987b4c1726280511fa531f660c628acba3ec301c55a2587cb23ecc18c7a0a41292c3ec5cf4180e1e0704838c73414f60b7b0fbd8205c3f0e1fe719b887de42ef26f510f695eef6180233f10b9e5aef610020b210f465cef610020b41060658ef646360c00a1ded514410017dbd8b4e93ca497516dbd8eea85aca9b7b15c90ee9831ec12f6177b053d855ec3ef617c70af385c1c142e176704d48c5a466e228ad0aea8334ccd7b09750bc9879542d655abd862d8596c2de61df305798252c2c9646d0be5ec7a343c995cbd84e4833a416d23ec6ba5ecc3c4100154bd840085d24129a0ca11a7e562f62e0e157b04bd8759c88d23702b05ec5cf43cea3169068382c1c2e0e0a7b0f3d855ec2bce1d67145687b4c8f2241d104e954cf6f03a1e43057f974f2fa7b0bad3dee574f6c07a1fbeb69ec5cf43ba60a63040185c4c10461f830bc18ccf42b8e1dc70f3d87dec182e08670b5985f7418394e3d8b9e8774c14c60d07058385c1c3e0e0a7b0f3d855ec3ef60ce70af38571c3e8e161719b882b4c152608030b8987714104616b30fc1877543cc9503d8ff294872c07b17cf3cee500f63f960c2b0b79877cc1736165b051d824f48fbb77b905b15ef7618021ec50f888f24412ce1d670bb3829ec2af61f7b04fd85c1c2ef6316932eec2ec476824a1cbceec3274106a41dd04f298772e3bb1fc30b5b547763f861d96b0eec7f0c2f5d41dd8fe187b0c3b865add0bd753b76180216c505d8876c415a21e310b2056b76f98a6e8515ec8966479725c1d2c2e9d3742afe09d7067b9b272e9bb15c90b9e8774c175a475d33ae831743cba162f0b5f827fc2ffe16ef0bbe828342ba209671e6c822b2cebb415d31ce51d76180215c90b9e8210418820a710b38825c42fee0c0f0bbe8283412ce1567053d879ec134e1fa73bea87bb412ba0b53049e857743fd9415d8600857242e7a17810fc0856443b220b91051b854dc2b0217970bbe85b1412ce0a7b04fd85a1c2c8e15b119b49567410ea1ea30bec82a4c6159585d8ae485cf43ba60c950f4a82b3c19be083f0f1f82dbc13be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79cb86038339c2bce33a7369e9fb2c2f6a1ed2a0e5d38f4fe217ecb86009b4f42baa4b050f69859042cea1ea116015eb2e2b92156f048f82954101278cb053d8301c198e1f2505e287d1c2af6170704d48ea745b4d78cb8ae48341c2e8e09a91d4e82f143d1232fd0f925fd2ec5c223351ad35bd2e1802173d057a87c7c10121eeca3a5c5724511a544324a58579c17ce0a7b0abd8341c2e8e09c7040b8209c135233710aea85a2412ea0965052a87712929715c90b6982b4c9c7a09b50bda8cdc413523fe5050b85a242af60cc904b287d1c10121dc4a525c774c66e236150b595892e11a20a68a125c2cf411461dbd18a885b6a989715ef3e0e99282a89715c90554828dc2a6e4dfcac25c5cf414fa5a82a425c5d9c48a21f7b0bbd9eea2809709c9041a8574c4b322e672d0583124ab16093d05ae831a411ba1f5d2d799849416c61d7305d1822d44f261d6b1cab8a9faab1709c9041a82cf42ba60c3d298582f4c2ae61e7305b982d8c10760c3b051d858ec2de609f30ef982fcc15e60d1b0aad8c7a413961f1b0a9d830ac17d60a9b065d85dac3f5a1679053c822d43b2a0ba92d858787481160bfd0efe85db2811732830f0985db2be170c010ae4829c419ee09b70fbb824542d8a4d30ad85c2cf4a3e66ef318bf87c72a6170b3d30928acfc497e16f305798252c3cd60b9b055d9842c16c61683053c830ac3be60b6b33395842e18760a3b0b1d827cc3be60bf30fa5830ac2ed616793505829e2b417086d29055a82e106a15d326f9854caa41708350ae99f5cc3be615f304258592c2b9617cb0615876ac15d60beb054d82d6c3a760cbb0b3c829e440f662f30bb1820ec1876163b0b79827cc17e6094b0f3582aec63d21f4b0bb596bcc127a75f305e9937ce10aa325ebaf9c20d4167a15d30a99879cc16e608b50eca907cca3e71e530efe8344a83e76ef318bf94cf43e396ef3859e876f4650615830f1c8593485aa1f1cad79c2724187a0c69046e87d7493a962f3840082724167a15d30afe876f4130624bf0b41828e412721e390b7982d8c1302094b0f158206c63d20c3b0fa085b04198209f30fa58786c3db673730ed9831a474b57373841a829a410aa427904515f5ce16d61f9b051d87aec16c617632fe9965cc2de66672acb9c2cf42ba61fcb125f859e42bfa767305e9875cc2ae6354b1af75d9ce2ba630df0a99599cef4e677b9049e5e9ce1392083537dc8574a94e7080104e4820d4167a0b190f8c8226419320a990f4b822dc119e16cf0417830bc3c5e1d2f0f0085c04197a1ebd063c87f2c10560c2b0515858ac2de609f30ef982fcc3fe6170b0bc58252c19960bab0b7582aec1a161d8b0595856ac19d6099b0f6d854ec2d160b6b0b2d828ec2d361feb05b185d8cf86644b3050782794123a0b1d3559877248ef96ab384e48574c2a5257332c999d74c2c92093d0ed9854cc3ae61fa3051882ba2896709c9041a83124122a71330a9490ccc3de20d192b9982b943eca154f180182d3aae6715d32c99824f43b660cdd0a998584c73021d730b128d80a866708350b0e8273cb086154f0572964cc127a0a6d063685892b26709c914ec833a45ea5713384e4820d42ba61dc925198587416ba09cf049e9610c2ae6154f0a9982b9415e22b8ca519d08cc139e67d306068ba0a84671f8d0f8e5f0ce139208350ae9857942e3a1e1d068e8283c139e47d30ee499f4cbfa608a305e982374694e2f52afe9c20d42ba617230bca8a9642a6567d38fae900f28fa709c90ae9854a4eba66dd30ee782c8c5e2629d90eb987e8cc3916dd38fe682834f3a575d384e4822c49d727ed113c15e74e106a0b313a5087d44149e0bf90b91830d453b26720af69c2004167a4cd30f8c822643e9e082f063c95c0c8cc56ad38ee89b38295a70c5b041d9928aa5a7094b0ea585bcc3be6083b05ad9528a99a74dc32c6982d94122a43c324699d08ab1a751e3064e97d4a91a708350ae9820cc2c661f0f04f29ac8abea75c933da985e74145e17df055f877fcd5c57b53b1a983454199e1f5f05ef828fc914563538ae4820d42e7a1dd33a1182b943eca6c53052e859742c5e16bf04ff85ffc3d3e095f0629876243fda17a70fd38219c14f61e7b0fbd8301c2bce15670ee38ac643cea1eb5056992ca43aca0c9312b15b14e1802173d05319ce4c14821e990acc82b3c125e172f063e879f43a9e174f27898314c3b12156504e38571c14f61e7b06738579c182e08232b945ce4e2b921dd328c99fb8c152a1695058f85e7ce7060c530ec48271c14f60c070af38ac643cea3b8ca8c9c5cf43ba61d7d0b7187b8c156615370b3e8767c16be4f132a218762456321e07048382dec3ef60ae70ff38a19ab927083521e19024ce12658933f71828fcde261f8eac49c20d4199e6f130b075c24e106a0d1537898223a8127083505ef8763cde2709e53a1153c4e2b9208350ee99144c2f3a0a5d0b2e820dc2c5e0bdf04ff85ffce8461f6504af8314c3b121fed0bd39d78c3f4d4513841a85cf43ba64a1305be85b8c3dc609e30af182acc2a6e0a3f0eff9510ce8460ae50fb28767c16be1d8931215284e180208350b9e9bf8c3d32159904cb8333c159e0a2f04979d08c15ca1f650ea785d3c18a61d890ab28571c3cf60b071d4e8c00adfc715c9041a8774cd5c60d15054a85a5416ae17df041f9d08c3eca179f062987624e70609c70ae39d78e14f61e7b06038579c2cf615671b8c89104590a16c8a8f1c59dc2bee6b713a115fb8e106a6ae30faf82afc137e742304f282b943eca490305475ab8e106a66233bb187f5c3dfe3ee1062d8596c3cb625990b79877cc17e60ae50fb28556c18560beb0b1d85a7c3cbe0b632851821fc129a61a30f265dd8e106a48a33a1182b943eca5c63233194d8c9bfa3acea9b1c5cf4146e17bd053e8557c133e0a9304048314c3b1272832a218595419923d0306038241c3b320a7b0fbd831e4138e1fe70fec9598e15a609b50eb25198e2ba61fcb061585bcc3be6165b051d874f42a7a5b390bb15718ecd46) (ReplayFast.packedGroup 6 0x167b04bd85dec3da20955053d879ec2af61f7b0b1385b9c2bce1e17040387e9c142e176719b889104db720a150ff2821248e7632f50b8987b74dd72177cac03c27ec2b6168078ed89201e13f61dfb053d855ec12ce092713b357fee18022d010ae453fee2daa1ddd1b45876f46a9639290aad56fee180215c904fd8589c176216cd0f6882b442b1a2d00b6fdc30042b9252fb0538825c4115217f70607833dc175a4afb0506820d4b5f656fb050a87f942f6e55bb043b55bee2e7a73b91f1e957448be95afb8ee187b0c8eb94afb848e97c2c166d52fb8b7f833fc180215c926bd856443b22179105548275c175a0a0d23bd95dec2b6215fb0efd879ec2af608a70493985b4159a098d20ae55dee3cea08752dbd51dee3b861ec320ae56dee2e7a3e3d39dc82b34131a177d0449985b413a62af90453535ee2b921dd3223d832543d2a09df0ae882eb4141a747b333d899f418f60a7b0b238589c1a0a0acd0b51991eaccf74d9517e08789c2a4e1e75043a879ec16f61e470bf3834143da616a30fc996172e8f71dc30f6196172c8f7098d2c2e511eebb760c49283d561ee122a487ab43dc2eb480f5487b8ae49776c6345507b843698e4412fd407baddd8d82462d20d070b83829ec2af6162704bd8759cfb755bbb84fd877ec14f6157b063d8259c124e7dbb92208d0d2bb77086d275d926ec12fd75bbb9dc9e932ab771f55321d916ee2cf279bb853c8316410b23888a4ddc5744c52a0bad241d8910462d209671c5882ec29d7715c905f0858444cfa0c7b0b3d825ec2ef60a7b0f3d855ec3ef616270b738579c3c2e08070fd385c1c142e176704d48c79412aa3371122089274142a1fe5042490cec3d66473aa79dc2834175a16dd0be6822b28e77173d05318e9f41126177d1cb98cbd4175a09a2a19dc774cc24a0a730eee85acc782a17130f6e90f6c2ec5793b8ae9957ac63d216790b7987e64107624bf05b185d8c7302172329ed5d8ee106a0cd5211d984946d161fa305b1820ec7b1616f3051c968c2847715d305e98bd4c62261df3051c830ac14f1643b8fe5830ac2de61df32c999528290770d070b83829ec2af616270eb3891049b296fdb843a829d462d209190b83855ec12f61d67133e89104a19a307ca9edca71c3ae62792a1edc588c18e57ddb8b8682882bbb724412dbe8759c17e2286caaedc247c3f3217991c445e76e106a0c4b05258592c3c9616f304f9877cc17e60af30aad8272c14d60b6b051d8bd4c145608b505b1859e453da390d123058b6e173255eb0b3c5f36e12960b4b0b7987fcc107615bb05b1965cc2ec578db8b6287b442c0968db84e4820d43b9215a9202582d94146a15e504f282b943eca086d36ad59d6e1a0e17070f83829ec2af61f7b0af38759c2c2e5d5aa1adc559c182e5d5b922095ca2dab715c90ee99fbacabd6511b332d831742cba08370efb858bc2d7e1d8f0f4f82a4c10120d190b768269c8f3615a6b32dde96c196e636abd2dc5724f8b608a90bfb8303c2f6e08773cfe82cdaf8b7785b2a2d9046c3c7e445b058f5516e3f1e0b0f222dc2a4cd0b5785b866f9046c151d685b8ae48774c97360c950b4a82d5c111e0b1f0404834643e4a0cc7056391e6e14f61e7b063d8281ca3454b9ba08d82e3c192e0b0f0b879fc6c2c12080106008572418a674c30f8e87e34d9360a7b0af382b4c2da609b50bda859d466e24b7d1ff28285c1352333d0abd87f6412f60c790b2085e642c4216b904c08343c6ab20af2b64dc200418020c7b210e859043fb216210b5c831e41a1e17991e34826045486083abf8dc30042b92173d0ee98314ce9861f1d0fc695b0c14f60d07051385e9c102e421d04d48cdc43fb217890569831e43bce1d990f3d82b1c194a1e550b5985f74dbd5511b864d917ac1535411b8ae485cf43ba6541b0ebe85b8c3dc615e30a9b87ef42cfa1d9f05af9510c101246ab053d8341c138e09a90aea85a2412c9541bb8f59e06c137e4902bc0dd512c2b9263eb0aaf8247c10120d1933f5829ec180e0cc9193187a246a027ba8b3f5c774c18f608173c659eea4f7921e551d3a8a232c7d7173d2ef585ef4b0955deb86299caaadbd70c1d052187e842f1955eb8fe5830ac8bd716f30ef98556c15760a3b15545c7aed4d60a931e3387c7c8cd57eeba0559abacc6d658eb0b8785e7c16be1e57048f82a4cf5956aeb86008572414e216710f3885edc166e09b7052a82a4c3e4a0ac70f3d8281c1a320cc8ac75c57243ba6636b2fb583254152a16952bc18223abed70c010ae485cf486d61f75066b87c7c151e0a9304049bd2c134e7c030ad358daedc06160ea1b5d75ac131d7d6b8f519292abad7173d0ee9959ac2dc61ee30af1854dc3f7a167d0ecf857bca8860a55040487c948d560ac7053d879ec140e74aaab35d29acd4d6466b854985c4c133e57cab535c2a4c14ad4a6baa258314cf0d6096f04cf8a234a88674ab35e5829ec8e9615e70b3a82b4af0d70c010ae485cf43ba672ab06118288c2f7a0a7d0f779510c10120a552355829ec18f60d073a55826a4140e09070aea85a243cf61f7b36bc82b1c3fce1fd9065282b4c3b320ad90b3a831e42c827fcb0fe5830ac2b420a1f0b79877cca6f235450b2d8577448f146ab85318301c19ce15e7331589e9ae557544314469d2ac14f615e7056985ed43b124a2aba55c30042b920c7b06838271cc77a09a90aea85a243aca33a72015502ae180215c90b9e8774c18ba165d041b877dc2c5e16bf04ff85ffc3b1e1e9f04af85bbc15260a55040485bb4134e15a705d3829ec3cf61f7b063d8271c12ce1de70f63832942db20ad90bbe8590410a6098904dc9598acc5715c9066487b242d1235011b8c528ae1802288d2a2185b24674e702b053d8579c15a609b50b3a8cdc47fca0a170eb2855ec3d423682b815c300418f6421d2015c7a842c817fcb8600831ec3a8e16410b5c85912af9773cb35e58ea742e0e3a673f885af2e93c233033fa55cf2e2b920c530ec48b38c839609a90aea8a88cf3960a7b0ba387714cee1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4d05268790ce96e72170fa485d2418b60b71048485bcc2a9e1f2b05d5950dc88d27436ba5bc312c1496164b0b79827cc3be60ceb0b2d874f44d721f5d0606502de139215292b3e85da42de617490b758a7641496164b0f46827cc3be60a4d06758596c3a7a26b90bae83032da6f153d1f638316c2cb609090b79877cc3e560bab0b758592c3e927cbd0f2182b0c109e57ad04e487b14a86e4469361b854a4677a70372e5e875a4169e09c70bc2829ece62e1e4eb61bc2dc42a9e7437864e92ea2a86f167b0f3d8571ce06e0b710aa7832749e51703784e4854a4677a5cbd0eb482d3c2f0a1e4f06298275416721d64a3ebc20d42e8a7938adebc2cf4abae44d70a9e825343c9a096304fe95b5abbaf0801059e875d416ea0a4caaebc20d4167a15d3226b825343c9a0b6304b18751413fa56d70e9e9c85c185a1db317678292aadaf0801062d8296c2cb65abd0b79827cc3be60af306758592c3e9254bd05608303299af0c5b3a6bc5bcc2dd61e8cb26bd635c89af17430aa199462b1af0b3d0ae9825343c9a0a832bab855cc10c61ddb0b798312c18b67216ababc2004167a153d36648fb1c18b61dbd065085bcc17ea2188a1abc2fac2fd61df305f98596c3c967f96aaabc3004a29235951ee68761c170e1787053d879ec2af60c7b067d8321c3d4e4a570b20824c42e721eb1171a8bf44140a2390a52bc2d6444cd72578ab4854a2a4af080104a082d042a597c578b79959f2b8af31d72a2b5b15e3b3217f8a62bc27143b49745784ce89272a8af15ad322bc2b0ca42d4457841d828ec2c7616f30ef982fcc1296164b0f2d9fe5ee42e153cafcbdd2f4e42d6f97866e878f29f2f094b0ea585bcc3be60c4b0af98af643e916b978a948335411697397841d828ec2de61df305798252c2c964d9795ec91b42eb2f1563041d92a5c1475459784e49e65e3b924d7caccbc27ec572a4997853d8259c5159519784ce926eac32f08010f2c89c0c602d5e9784a083342dd2f0b3d045f8fb8442921dbcb34bc27242eba1f5d14e3877742a514a978b79877cc15e6629795ec945f2852f167b102e875eab92f364d310b855ac548631d6aa4bc774c8af21f130b598775412ea09250f325c25e1802173d068385c1c14f6157b0ec3825ec3ace57150fbc59c5e2e7a1f790bbc8a26411b20cb918185cc5e3b0e228ca98bc574c8c2e0bd33e248dd3c64c96d17841a9c85c11ca16e53af85945e2ba67c493c44854cc12460ba32c7e5c45e18b61e5b0b7982fcc2c760b633c4485d8a9c2f0b3d2c68854f4efe229d8a30bc574ca2622e391d8b99e545ddd7217afd482722a42f0bb9310bc27242ba65ed3050e97f9c12520d150eab859dc3e9e0ccf05ef87f7c147e08330b199234cd6460b653f1157f9e106a4a7326f385e743fae15f7051785f7c3dfe1dff1f7090f0c4b320915057287d942d3e61030f2f5379ed1b608ff041a87f3c9ace0b6504f282b943eca7366b8f3ddb9c180e0a07053d879ec2e8e67eb056388e32edcf0cc90f6487a242b127ba9060897fec18f61d7b0b2a829ec16f60cc704638f632d9cf1dd313fe833242e260c0704838b28c14f61f7b0fa985d1c138e08170ff39b6f446c55f679e0a8e1a464294f67859e8f7642ba557679b0482eb4b775476784e38571c14f61e7b0af390d6ae6cf098f0eef98d9e1a3216ff067f8597c60060a9ea6b3c200413920b3d0ae989664f2767cdb0a94855a415de4da728339569cb0ce0bd33993824f419d22f530ef9857cc17160c2b05f582c6c11360a9b05ad87cec19761679053c8f74c2b06093904c085b047d021fbeac33d84943bba093d04369aa9aa0cf0835059e8574c9f4e311305e993fea9f4f0801059e87cf4497e16f305798206c179a64a7041a830f4e64e61250b6a97c9cdb4f0ba305b15369e3f1a1f3f2a935569e100209c9059e82474d54e093d0eee85da419d26125321d9e76c5ea61679053c855243be60cc10af982e2c16b63406b553c20d4167a0c3d399398494782a16d505b185d8cc87635ef0afe859e2c94f093d14ec964cc16461df32548830ac2cf20a790fa0824e413015f27859e820ec14763d8b0b79877cc174617bb061585dcc13060a78b993c20d4864e15d2b193c24544639432785e9876cc2f66737d17b885d8aea4f714d04e65549e2d8a6dfb0fe68777c106a1dd73a4385bdc19fe16ff3b1d87fbccf8e171105f0858444cfa16b1055883334131e5ffb063d859ec2ef6249d04aa829ec3cf61f7b063a828543fca08870b1385b9c2bce08070fd385d9c2cbe08490faa82c248e7679db0f6e855242ae20968b3e3c30042b924c8704c79bf6cc28e4b4704d487b4412aa52c7053d831ec12ce081712208cdc4dd8e09cd0f138249c3cf6157b067d8321c3bf66587153a8b8d2dd8f0c010b9e824341a1a177d0b2082c0c3f2609311889829cc48e952c78600823ec13f608870b1385b9c2bce2e3504989a31c119a244132c38a99ad18f0c010b9e8298c139a090d0686859042ef6249d0fbd831d4142a17671cb985df413461f9319da52d1e2e7a0d070b8387c1c14f6157b0fbd8589c3ace161712208cdc4139a090d0bbe82c0c3f263113053988ed2c28f15c9041a85cf42b1a098d0ba685534f08e5ffb04d48c1f4e55a0ad1068385c1c3eaa0b09053d855ecf3b608fb0eb3855242efa15710f6c82882f08f0c010b9e87b4412aa5e87053d823ec110e16270b738579c3c2e65870b20859ec2ef6249d0f3d87dec18ea0a150ff28201c3f4e1767042485df48e7608930f6e9bae2cb0f0c090510825a43b32095d0b3c824f43f960c2b0b79877ccb2655e87860085cf418f60967040b859042efa3371060487b6411260a21067d85bec3cf60b7b0ef38769c97d94c87868c961eae90f16f7067f85bfcec761fef2c43c3004dfb665073e8385634d60e1ed105d8827ec3bf60a7b0abd831ec12ce09270b20891047c916b078ae497fec13520d0d0683829ecb7f57d07b403824c4900e0bb10f6882b44bff565078b9e85c4417c21611133e97fec18f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f770f629693ad8bf0b3d2ccf9c17c2a7a6cc9062d8ba643b7a16f3253a94e7ae0bf7f9f1cd482d8c8ede23e4bfcfc2004167a539f23b78552c3a9609f30ef987c2c11560b5b0ede8220c8b3d539f840082cf42ba6153314e385aec110609f30f85822ac8b3f0b853ccfc78841861599f84e482cf42ba61dc9254f85bcc18b6083b0a9e8f1a411d21ddd0a998a71c2d76088304f9822ac17094a9f859e8574c2ab60abb0bdd8a7643b7a15330a9e9fd245d31549f859e8574c2e3a091d061e9613ce7de471f069187c8c642a5f670b798556c157617bb0ede9fd242a65471f840082724106a15d3260f85bcc15e6094b066587cac10360b3b055d85eec2a5215330fd18758c2ee60c3b051d8f05413e61df305958786c2c960bcd310f875a4106209810ea89495c2a5a16c1056083014126a1548b10fc2cf415d20b8505848260c13254c1f840082cf42ba6161b041d8c8543ac61763172287e8c40d22cf90a9982bf42d761ebb0a96827cc3be61d510565857cc13020d09041882ba2e7df0835066a82b5459f23fb90b798c852dbdf15d30ab585dac2de60bf3055d858ec688959ef84e4820d4d72e44ef1cd4547be2ba6094b05a585bcc3fe6083b0add92bbaeddf15d3062d8796c2de60bf3055d858ec95df436f0a995cbbe18b6165b0f2d85bcc3be60bf305798592c3d1634d92087593beb6de44d6a277c20d412961d4b0b79877cc3a56156b062d820ec16b608b5203c8758cbcf20c8527a48bbd28edf09c90eee9583ab6df3f7d1b849d2f296df09c9041a8574c11ba53e0a1b7c20d42a8a1fa305b15b5be2c8e1e47053d879ec18f6096705c3911a4fc59696fac5e8c5a292df08350ea29a522a2df08350ae982f4c2ce60b6304b1875141145766f9658825e2acdf08350ae9854cc10c6154536c45a9be13920b3d0ae982bcc3de615f30b79827cc3be615eb062d85b6c10761eeb0ea587aec3a7a153d04b1876cc2a661ddd0a9487d7411461f3d04fe95ebed77a0c4cb3d7c30042ba232950498859045862357104bc54ebe106a0b63041d828ec2c7632650b79877cc17e60af305f58796c2a7a66af04f29dabcda5e7eaf0be79d2f2fd5f0801059e875d416ea0c4cbb57c213c135e46aeb357ddb44e26146af95ec85ebaf55f0835330782d94166a0a35049a827943bca16e5047292e3c3a7a153d04ae85774d25e1e4305b1820ec147616f30ef985bac17d64d2f3d7c83274da5e1eaf0627859bc18de15af065782abc3b5e244105498314c12ce3af935a1574be2eba3ca4b697c7f0c3f7d4d2f840082cf43c9a5dd7276785c043d7a1e8cb497c5cf4845e097d0abe828dc2fee1e2f0f5f831bc2abe099f2767829fc18a6169d0f628d9242bce4b15053d831ec5d39422fa5e787abc189e084f0b37856bc2d6e1d9704d7821bc195e0aaf0600857249d9e1daf062985a7464ea29f133ad82a4ce29a55d10b698579c14f617a73fe152f3eeb9e0b19056787b3c2c5e172f27678573c2d3a4e14bae7c775c2b921dd33e6783254152a16950f3b8233c11be0cdf0f1f85e7c163e76cf2767d013cee9d76cf8b6f8314c2d3a0a9330bc85b4c2bce0a7b063d8271c12ce7bbd0f325f33e16621ec524a79e53ca19e78cf0f3f831fcae9d78cfb9a797d3cae9e1d2f0adf92d3aa19f08b70ebb9adc489ae1f76afa7c30bc197e0c7f3ba7dcd3c969d574f864e8f41488d27b4f9e829a2d4975267b8a5a7d135cebe1734fab8489ae446ba341905b185bcc12161d2b0af58c8d4bbae6749226b5e53e2aea16cf3827854fa929f1f8d0f889693cbc9e16bf05df9c43abc9f664f05af8767c962a169d3b265993e11fe684f0b4e9a2d2b49f0c010ae4831042ce21e7106548303c10ee17b70b9e85a7418a6476710da8c9d4df621564ac27d213c1391684fbede99ee2909f1dc93d3e5c13e89ae0b632b849d7c2809f0801059e96e3cb5a259d93af885c04197a1ebd3d6c98f62b71f15430ba191f5a971f0b3d062d8596c3cb616f30ef982fcc3e560beb056d858ec16c61d630f21823f4a31e16bd2eeb85b0aa31f0801059e90c3c16320899064c87a5c116e08cf0b67830bc3c5e1d2f042782d3c2a9e09850f2782754167208c53787911a418f6097b053d855ec3b0e17c70b838285c2af2316919b8825d42caa152526de5bc3e3ba66717384b8761c2f0e3169053d855ec138e081704138cdc4cd7a5496a187d135c3f7e0cff0fe78775c2dee17af0f6287c442dfe1ddf288785afce21f169d204a5443e11fe610fbede82a7a821f080104e49ace49d7208b1219c854a2ac1f7a7d0a945983e88ae79770fdf85cfc2f9e520ea507c2c242e1243f6a907da7dc3f9e1ddf360787b142f5d6c0fac0785afc137e0bbf0ad79103e3f86780f8b4e9f3dab01f08ff0b7b85ebc3f86600ea807c24347be1600f8f8885bfc3bae0cff0f0a85a747a0a08351f1e9433451da097f3f1682bbc3a8a1f230eb158fde696a09b0a1fbc200413920c5b0b2d85bcc3be60af304a58592c4ad20980acfbc2674a19969f7bc7b95bdcd99171f78ae98316c2cb616f30ef982aec197615330f398554aadef083505a29e3dc4b32155b05ad85bcc3be60c4b0ea59c85a85ef3fe10aa95f3de1802173d0fba823d419be15af184287854ea4d78f7841a82ee4168a3f49310b5c3de3bbe0c010b9e9eddca6ee1f75047a856bc610a153f059f9a2743edd7b7786278add42c9e15cf314a82f3aa6ef75770f0a876bc3e5e08af05d782eb4b10d7577b56687efccaef097f24dd82bbaf2ef08012bdb8252c2a961d4b0b79827cc3be60c4b0475857ac18b6567d0fc585eac3dd615f30fa485d24bbae1d3d0a9e9d1dc89ae094d0f2682b0419420980ba3bc2004167a15d3044c82a643c021701065e87af43d1a0a4d0f368303459f20b730f3982e94191157b7840082cf486ae5dd72deb82c6411320c990f4b822dc119e16cf0617878bc3a5e1e010b80832f43d7a6d37205b9c6dcc36e084eb8dbc20d4168a6456b0dbc78543d8a76b7275b9335ce42d4eb7ba6b8312aed6f) (ReplayFast.packedGroup 6 0x1e7f262585dfb1d8396c17b60c23bc19de0d1964a065b06adc2097ef360cdc5c6eada6c18b7f85ebc19fefac18f62aeb06180215c915b6a63041a3276e1192185b243d9228ad0ff88759c2c82157b05448c1b3f983ccc104006f306138a394cee60c20ec2c7616f305f994d43998317312f4b87cc3e9830861290b92ee3a98328ad127a653062abab0c10e9e69306106a1de557406130651b274bd54606e306167a65910ae966306180e49973a3e6a3062c3aab412c68bcd03e183d1410bb16c306167a15d3062d8796c2de60bf30aad82aec2c76176332c882d8bde831d3d19328316c2ec60b630b798556c15766516f3a0d31f4e8fa16c90f64830042b921e890ac48f4145345ab418aae8c994c8a18b4185dca9503e6830b3d0a9e874f43aba0b5d270b8a7642de615eb0b6d820ec2ec60b63045193d443e7a09fd0b5d8313413e61eeb35de69506c42e161d2e2b82bcc2be66a6f0b79877cc18b67648e4a0c2eb419fe09153abea4503a2834f6705b16450660c63d051a1a8fae482518141843085c44f7520c7b0b3d825ec2ef60a7b0f3d855ec3ef60c0704438579c3c2e1fa70b838285c2ececa41310b9c6dc3cfe8c40e520c57242cde0c6f0f979ab4c13521e895120c5cf4122a33713f7083324695e178305c18207411da0ad2c620c790c8371f441841a85fa42e6a3da904a58752c169616f30ef987fcc3f960c5b041d857cc16b615bb53c08790c16c617631554bfe0410c2f3810bd77fe0612fef781043685ebd47021e7f2b70823bb1f0377b90b1e7de06175a0cff0b7f82bbdcf0316c5203d69e062f5e3f4905b185d8c55524f6779c08218463ae0cff49c0825fbe7030b3d0b3c8fcfc58319381c1c0879fcedc1a38190eb8c75ca0c183818506992853b020cc50f3767606180215c90b9eb92042deee9010fba823d415ea0b3f04e682eb42c4e0927053d855ec1a0e17a70efd8c5a417621db104e8bdc04135191818ea5b8606438e3f48d0c0c20d42ba6153323b799c84642a16d52d3e7ba063d125ffad740d185ca62e76d113027da063fca0a15052f8327dea0216f30ab5a8a043be61d4b0f5d9165dd50309c9041a8574c2a521f55045a82e542a66476f190a68a062be60b5b6a8060a063f2a4b48fe40c2ee43d8ae4815640ba203d90308931f6a6b2061802173d0b4c87a64179ebe010ebc652063b925a7cf240c30042b9215910ec88275c175a4d951620826c3d10316f704bf830042b92173d05d6943349b2a08f5057a8589c124e0a7b0abd8341c2f4e1dfb18b4876c4dd92f7018ef487ba42fd9d7018b9e875f4181e50cd0bbf71c071a021ec50fe7b2c0419ee77d526ca8cb642b4dcb01f98082cfdd201f301860085cf414c60a0d05d6943349b2a6295067a821f43c4e1e7b045387b9c2b461f2cc680c5add5201f50185798556daa033f493e3f65406180215c90ac885e4413ae0bad05068926455b208acf480d433412fda9018627859bc2b5e0baf3a9a87ed4a1999101841a82794d3ee76d115ec8dc247e91be019fa693653bc030c9d0b7f9f3dc3bbe0c9d0f0a9cffbec0309c9041a827947e921f430ea18556c3ab60b5b0fad85bcc13e61df30ff98562c18961fcb0e95831ac2ad61e9b041d87c2c15960bcb0b9d87eec3a961ebb0bf9822d42a522bd926dc6d006163a64eeea00f8004a4fe08ef063f829fc3eee153f0f3f8573c2dbe16d75400c7b143c2ad0012234832747a09d001864e8f414c7fde001beff8287419fe5fff3fffdf1fc2f5d5fff85dc87b1411fe1dd70f0a85bfcf9ee1ddf0f8887f3c2dee73ff9e8282bbcc7ff28ed1f1e9f8b2fbff0b3d0ae9854f48ede1533055d85aec3d7609bb0b79827cc3be60bf30635855ac2e36083b045585eac2f36173b058d854ac16c61763047c85e8c40d216230491827f43dfa697f0f62833fc3e22080104e4820d417ba7ff1104787a4c11fe584f0fd685bfc3bae17690f429f57c16da1fd90ab8823c419e20981062a83484907e08b505b29adc42ef20b870f3d82b1ce6be757f8ae48774c192a169505b7988c4163d697fbe3f82ebc3d5e166f063787cbc189e15af0b5b8765c10de15d105d685b14133a0a0d24dd85ab4fcf2267ca93fdf1fc3b5d627f8fe198774f8ff2bd9310b571fe139208350ae991efcab7e1e431e34820ecae1216f3055d854cc3f460ad533df85c74187a77bf3ccb8f052ef7f1f5d0f9191c7acf7f53af3d5751efe163a64ef3b778e6a478d2153d041d828ecae1216f30ef982bcc2c9675bfba5e9b45aab7f08352a4f9957cdbde584f3def85574ad7e1de538248330c168659ef1034830d4d8be7aaeab5fc200413920835059e8574cba7e29d90b79832742c36083b0eb18f1a4bcf22e450fd1881a459f21533057e87d0c19aa17690b5d87aec2a5a0cff047f827cc3be61d510eeb85eac2e7615f304c087a4c907e4e5f32ba900b4caea17af0b7b9b4faba7f73ef238f5b4fe100209c9041a82cf42ba629d90b79832742b160c4b04d58586c10761d631e34979e43f462069167c854cc15fa0cfd0b7e833542ed216bb0f5d854b413e61df30ea885eac2e7615f30b55826043d26483f0b7f9f3dc3d8a603ea41fc20d411ca15390432580fe106a15c52bef93f7c2dca3ce2a7efc27c4cfbe0b48abefc2b3ccef167df8eef9a2d4d09d7bdf840082724167a15d33eaf95c2451b21d631e34979e43f4620690a9982d0c15fa1f43067e85bf4157616bb0f5d856ec2de609f30ef987fcc12161d2b0b8d8316c181617ab0f7585e6c2e760b1b05a5854f43d261fad0a949ffc42d1a0b6d0bb4823c419e21f5104c087fe4180a0885107c85a849cbe0861047f833fcaebe1dd70b7f96d7aaebf0c010ae4821041152425eadafc777c3f7e17af39afd8d7c2d3a6778b1afc7b14e21e610ebeafd557c19ba153d04cd827cc14b5555f90b38a762cabf09c9041a8574c1a4620693d579b17c19aa0ad50a99856ec3fe60b4b2b075397e3fca1e1505575597e2b921dd30b2e879743bee09ff0b9485ccc18fe099d2bba5097e2d6e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e150eeb8777cda5e9e913e7b9b2d47a0a16f71f1e8a3b45a7a1ec5041a9843ce7fe7b4f0ff78565473021f23554867a46106a1f770a9f8f414e05a1ec514769ed3da00274371f1e823bc113e2d3d1cc087c8c2b2a17ef5548c58ec4ee259eec548c572417624edd189274a4619feac910f0aa0a443f86fc90c148f7245f92316df5a4885efbb9237cf7365a8777d8341ac918ae78add43f861ec556406d2463c2a6d2f0f9f9c534d96a4d950fdf612461802173d0bbc9d8b43ef19891857987bcc2be616f304f9877cc2ad6083b0bcd8752c3d7617632f6082d8bfe23bb110bd76fc47de221dd2ef88c242c1916fcc0f788c5acc2e267d6ae788c2bcc2be617f30b79877cc3fe6083b0f5d87d6d0e2317635c6082d8b762308357a808279545027c7f0b79877cc2fe6156b062d820ec3a961f9b0f5d87fcc2ec60b630fadae304bd81ed118ae9a044561826d890e9e854f43ebadcc105b18e604c8a215730a9987aec3be615f33fff82ee43d8a08ff067f85bdc3bae1fbf313f87c443f9ede00c088fa0445d3239a90e9e854f412ba23b97c08833fd08220bb9450887b15f42286110fe1a68430c2351dd0b6b7e847542216d70f88a54033423153f0ae7bc84354231fcf0f9fbc8431423fde10ae47c84611fe1ddf0fdf87c443c2a1fc30b7f82725282226b91a0c85bcc2a52156b067485a74106a610f3da78fbb32823c4110f59832758e01c411ac279f57b0823b8e10bd77e046e97a70692c11bf185ff41e811f570833fd0022a0115c708765c3e5e16b70627be38340230bb90f62b5f8300230c010b9e87dd411ea0cf5066b82ddc19be16bf059fb87843eddd7e1f3f085e5d5bc1e7e1860085cf587c216990f4c82664179e15cf15ba87f0c3c2a15d105bc8a5d42f0e0bb50abd877ec6c11c3e18ae4a1785fbc308a906548dbe53bc31f7738eeb06835bc316ef05b7857bc136e0cef0b27823bcfa7a1f112cfb717875542090ec2f0c30042e7a8ee10fba823d419ea0cd70b678337c2d7e0b3f70f0aaa84151de1e1f570854fc2d8a15d105d6b3b84610a1fc30f66932556a41cee1dc70856bb1dc30c010ae4be3842b221d910f4b8275d09c216c5757085b5d69c2b8e10ecb7ab870982ece13a5e82bcc2be66a6f0b79877cc18b6083b703087aec3a7a48790bb18788cfabdece1fe30b8185ff4216f30aad9528b69c31f1105d6826c43bf6157b04938d26309c3aaa1064b7e3862d8a98e0dc70df1fc4272b160cc70c2cf5ed4217cf6a3087cf4131ea4c10436ad98419fe1ddf0ae48774d44c2896105dcb5d8418ba7af92b2f73d8613921dc90ad4974f4b09dd761f3b0bcd8416c5e761841d858ec64ca16f305f9832743cb66d2f0a9e85bfceaee0b6533577cd86139217630f11ab58418b676ef0b798252cda5e0c9d0b7f9c3dcb09e7256d6b0c574c3a7a153d04ae9f57c2ae648790b5d87aec2b7609f30ef987fcc17b615f305a58218cda5ed400c4b0ec58410dece60d8b0c20d5ea0209e5514085bcc3be6156b062d820ec3d761d3d05b1a4404ed81ce618ed7859bca32e0baedb30c574df8c274bd057987bcc2be617f3353785bcc13e61df30ff98316c10760bdb0f5d87d6c2a7a176327b38c59b44c30861290ba3185f8c376fd2969874f42a7a5823368b8866414758c61c75085ebbe8c30c5b167e9cbbba8c3c061703085bcc15e6d0613fff8763c3f1e0b8f0f478783cbda6d921043085a3c8612687ae830c223cf8fe1eaef030c316c10768060e030c777d2f418061eed0874f3ff430801041d828ec424a16f30ef98280411c2155b05f589244f55d97a1e6d0874f42a7a96a1067fb768410760a3b0b79877cc15e6094b33578592c16ca08ff7ed083275074275bf475060e863f1e7518fed0e4684eb7e098eeed0c574c2ec60b630ed9a1a839b430b3d062d8596c3cb616f30ef982fcc15e6155b055d82fac2c761dbd05b182a0c19fe08ff04c7aba843c2aeea148d0e06842f7e1fc360d0c2675f90181a1ef50879fc3f8659f6ef50d665cb17a26e4f750dd2f43c99aea18430919451d431f110fdf7da86189217cf555075a865106eaa0cb50d9d443aba176305b1a1a86e9c2faa18ae982f4c2ae621cf0a9e7aa863d3ae740d550c2a754541caa18b238791c14f61e7b04b382e1c515a1f78d150c30042b92af21419085e043f0215910bc882aa42d520a370a9b8275c2f2e84a104309485c16221d96c250fc2843b2e5ed36c9085b5c141a0d190b6282eb56a41f0a18562ac2872142d0a1868c8a403214309fb0efd82fec14f6157b0fbd8259c102e0be714569fb835e430c010ae48210418820a710b38822a4195217f70607826dc122ae32105648301c14f60967499085adcbda6d92124b087ddb26430ac54c6078c8610c25217058885adb06431ddf047fbd4837a430d190b6295d9b3a430b1f040487b24659a757ec690c2c443d5df5218f9fa64836a430bb10afd879ec114e0cad04568588c12ba32650bb1764871682d5c0cc90c30042e7acc210b4c87a641332172f05e78593d384209150ae4834642d8a15d17510825e43b0e0b870bc387e1c14f61e7b0abd82dec1a0e1e470efd8781c652a16050b6487ba44d5dea21841a8313cbda6c2216ae098e442b9e0ae51c6d820243a9dc221b3a8a2d042ec615cf0b119a18338430861290b82c44189dcc218436bc705a382bbc10b0a87b15ef820d190577ae0843afebac0dc10c5745d0420809054f7a086180215c90f648301c140e1607053d879ec2af60c7b0683833ec190e1dfb356987ac413521e310b2082d64fbb5f7c18b9e8774c2dc615e30af78767c1a3208091566901a37783e3c10b3785dfc2bde1d9f2f6985b14182a08096ae0934c43cfde3c18bd797b4c122ad5c1067fa7705ed81ddc185d6b9e033b83cdc1064f94c0c2f7dcdc1868c85b15928248413d20757062ba65c570579857ccd4de16f30ef98316c10761ebb0e9e921e42ec61db33eaf7c707a382091540e07470610c25217058882ebc1a328140c0e0c20d54d820bb90572b9b051d82) (ReplayFast.packedGroup 6 0x1df305f98252c2b560b6b0f25854a42f2a08b5054f8597c17320b71041287a942a91f5f18b2f87cfd4be20a9f4d7882bbb4be30aef041a85e551a62169d04bf85bfc3fde5bbb05d8876c42da21531049897feb23e315c90e94856a4193abd710fdfa9dc5f1e2165f427882ec413f61dfb053d855ec18f609670493b6bc535e21f6f0677857bcfb75daf18f8fa93c335e30801041a856541732db314e78b6ec536621fcb0415afdc42de609f30b858342c72a20a30ce78caf643ec20af30af985bcc3be6090b0e95824ac3ea220c8d278c767cfb760c9ec278c274412fdf8f18430bc3c43f2209d106778297c193edb314d987c3c63e7e165f0577899f5b7620c7b5fb8829ec17a25806dfb8c27243f960a2b0b7982fcc12960ccb0f25854a53f620b09051e85d234ee30c010b9e9e36df76216470f2382f8414f61e7b063d87fec2f4e1e27133e821243eea08f5057a82b342ea6081cdeb8c76651ce21fbf5cb8a35c5b8a2097ec6b8c5cf42bf61dfb0f3d855ec3d0e09270eec8770c12061dccdcb8c3004139208350430857042cf215d90fe5830ac2d0e16f30ef9829ec12960b6b063d854a44cfa1f6f0f8f8217c3eaaca50c738c27243df21ed10fdfa11c564e208610b3c87f2c1456d2b10b7982fcc12961e4b0a9485d242ed2f130d938c30042e7a0bb104fd857ec3bf60a7b0f3d855ec12ce1e870f238569c124e34490b0185f6417021fc106108773445ce2440c238c28f530e21f3f0b7f995db30e30c0104e4821842b8216790fe585bcc12960ccb0a94b3ec42b620bd14fd88217c16be6506cfd8c20d43eaa0b09057473ec62e7a09fb0afd829ec3cf60c7b0f43899f410fa17d8c3d8c949415e5fbb18f688f8c41761dbb1853c859e4173255dad5d8c2004106a15d3053c859e42e920c4b0b7982bcc19960abb0a9985b54116a0ae914f68c30b5b6309ad71988ec931b6308b50fcaaf2c36b63091d39cbb4ac5ed6208014cd88af647c1a0a790bcc8a30b33630835059e8574c15e615f30bf985bcc3be61ff30ab5876ec3d761f5b045a82b542a661d5d0b918558c3f6617a314a67dac6106a0b3d0ae987e55796208791f06828e42be617f30ef987fcc3d761f5b0a99876f43f460d233acb74ac63f960a2b0b7982fcc15e6094b0f259365b79631f990afc881a42ac5ecb18ae48341c76e1ccb1855582eac98adf4b18ad6becc51681d4b1840082e6410f23cfd0b3c826042a820941701882fe42b8a0839067c722c6100208350ae982e642b2a08b50ab5875ac16d616f304f9877cc15e60b2b0ad5854ec185616791e7e826042a8209410f128301413660d230b097ecc62b5a23b92e2b76cc766620834cd98c20d4173215950b3c87f2c4992082ad998c5d54107239c8c998c59d57461e331dc6085d8b466308351fa482794d3ee1f5b13848af633a630d1936c87b4c68fba153cd698c56b415c271b6c698c20d4107217551d04754c7b46209d2ca98c314c2f126d3d0569714c6139208355f1882b5419aa15290ea59a9f43be615f315ec7c4c61392be3105b4854a43a964f970ef9829242be6517cdf18f98c4952e9e31e718bb8c62b36165b37cb738c6106a15d305b58596c116a17b30f1e798c6106a15d30ab587a6c18b65298dd18c875411a5da318b89bb2033463e2310f3a8ea741a0e1f07053d87dec2bce161747c8788c62e7a5d290ee9708c7b8620c9d1f1e8f4150921dc31864e8a3b338630a1d058e8323de86255191e467d0c63b3a59a93b70750c61802173d2c3eb9d043d9216c9068382c1c47ea1589053d879ec177a16410ec38561c3f823748c818c23542a65e03185cc82093406308350436b9945aba208190e9abef442aae0a7704678237c7b521d4b1cd4877cc3c860b5b78688fdf42dbdfbd199318241c3ef61fe70aeb82bdde7a1cbd18691877f41809f3d19ed48252c3a960b4b0b79877cc3fe6090b0e95820ec16b615bb33a4a37442e7e2aa8c6e8c790cec9a0cff36c8757462e7e17cf52e879746cbba0c00d2e8c33fc180215c9041a8774dfea21e43486882a542d2a1557053b878fc1652f0d10b6f82b0c7efa1743046187abc2ab60b5b0bad87d6c2de61df305f987fccc0521d2b04d5855ac1276092b0f5d87aac2fe60b1f0acab5d4559a20c070b038781c14f6157b05bd831ec3df61dfb0fc38b4f43d6217790ad0874c359a30c01041a87b242d9215710ff8856243b1216410bcf831ec2ecaca51053d9f1e42eaa3a810b91833e4d8adf0d1860093654175aa450c868cc98c120e1f7b0ff39d9347239ff5191dc8575c2dfeaf50cfa8c5c8c3f2a0804d7a8c2bdd84a21fbf2e2b8777dcaa1d7518600820d43f2216d159a8859044f820c7b0ec4829ec2f3e3a816528876642eaa20c8d9a8c2004106a15d30b1085624130216c90b2c8301c180a0bf9053d85c8c19f209c70a9982b54e706ca510bcf7954664c698c10bd7715462b921eaf0f978e47464c615d106038281c2c0e0a7b0f3d855ec1a0e08170643877ec104e3371356987ac4135215e90a98877a477860974c728c300509221f8705bd8781d34a1e65186008259c2ece0a7b0fbd8301c2ef69a518f6485b243fe220fce528c87b410698a5184e4820d42ba60ce90b6a824f42eba1532e128c7e3504a3ac5104c77f146f33e0800de28c5b151521dc5184e88f39338a31fcf0eebab1462deee450e628c5cf4b6fa33710ae68c604b9c21ed2f228c23fd70a1a45193108b50452718451e7c89c123f0a32c5105b16e1463bbe0d190f9fabe4540a21fbee428c572413f61dfb053d855ec1a0e160715dc6814619fe9f90e028c3005c7221641063d8245475e19f918b7f82454eaf9af91867faae439f231e1d4a6063e4684fa1dd2fbc8f2e45e981b791859e8574c3b7a29c72bbe8556b8f230801041d828ec2de61df30579830acd521ab91f9c887efb97230861290b9e723e7231fcf0eeb8777c2dfea390f1c8c5625dd01a39184c7834642dee1f3f24f06f6461892ed11050e82c74123aff1105dcb3d842dfe08ff6948833fc3f9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4698ae9820ec2c7616f305f982aec3cb615330f39854f370d30b3d57148574b30d30b3d0bb182d8cc8a20c8343d48ba641a4617235bc8854f340d3086d49d4701a63fde0a9f0b2f82bbc131ec7a90bd77bea63aba5648d7d4c5bfc19fe098f0bd787fbc2cbe0915177679ea611921e9d4c6071ea6122a30ccc3d4ef645c251fba9859e8574c2bd60beb0b79877cc2ab60abb051d876f4db4e1532c9d4c574dcd520bd3057ba76a3075308350ae9874d42f661d3cced4c20d42ba6f5a90ff48575c4e1df5a9ead4ac3044751d5a9c2d4af644eda2e129174c874f30b53080104e4858041452eea90a9e8316c14b6165b0f2d85bcc13e61df305f98556c19d60beb0b1d85d8c16c61e2347147baa79d522c83062d73aa6106a15d30e9e876cc2f6690c90bb179aa7e552083b0b1d85bcc17e6094b0f2d8575c15ee3da919329c4c42a79f2a9840082724106a176305b18575de65217e90ff48206418321d354794afe25618235650bd887ec418e21f170f9b829dc2aee09f705fb87fdc3a6e09150ecea82a42ab616f304d5824ec2c260a256e6482edb41530b3d5c60876f4157616bb054185bcc13e615eb0bcdaf8a31e530b3d0ae982bdc7b52094b0aa58e6a4a3de16f304f9a7d243d360c5b05ed87cf419ba300f04317cca6c8a2bd290aad82d6c2de61df30ab58316c3d7676c0de94c2cf42ba6b9290a998aaa43ae6157305d1bea84ce42153d04fe877ccf14609eb05f595ebb725309c9055d85aec2de609f30f4d8316c2f36153d0e9eb7d2419b9e129d550b1784151e160f059ba3b837c530c4d0616a3e033c5316b30aaaafc435c53167306418a71b1c530b3d0ede8303415060c4ccb14d0d5cc9ae7aaed314c574c17a61db304318258b745315d305e9855cc6521ea298400827243f62087105a4874db645309796914c761c170e0a7b0f3dbb2c43c8e09553c6d6f0a6180215c90ac88764417220a370bcb8215c3e221eb104fd857ec14f61e7b0ea38259c3c8e3c911a5a82ad42b6a0a450f3c85813e0531ef506266c0a610021d4104a082fe3c0530c010b9e85a643d3215990ba78253c3b1208c504ea859945caa0978fbe4c20d4167abec969e482cd416c61763388bbbd04f112f3410b798348c2bd608bb2fc88320c1506cdc8e9e4fd7242a7a6cc9062d8296c2cb616f304f9877cc15761edb065dac7239b930c4d0b368594beb93e5c90e9e8596dc09271f6f2e4c2cf42ba61d5d05ae8a7642de615eb045d8754c2aa61fe30b36879cd0391b1c98ae990bdc3aa617e30ff1945bc2a6581c994e387a0c1899bec98400855743dea1d3d062d8296c2cb616f304f9877cc15e60d1b0f8d82fac3f5a156d0626825342a820b2104c06ab26179a1e2ce564c574c3ba60a730ab985acc127a15550b898257418e582c99d7085723f9930bb70acab80c3b993080905499840ce3cdacc9841a82b94c5b58cc9da6483125b191b4c9f46482bdd7b2194c986258592c2de61df30aad82aec14768710ec64c2bddef229c50f464c5a3c192e1d370b07bde4584a1b0c9859185d74952190c9841d858ec2de60bf305cd85dac411e08b4efa4c7724ef719f4984519092ce9c21edb05d1be143ee938281041a6dd2610dae749066185ebbce930801041a82cf42ba6ac495724828d4126a1de50672857943dca1597055b8783d8f12aaa1171c874f42a7a7a890b79878ac3e56155b059d82aec55520c3b051d827cc3be609cb0595854ec1976e14905e9856cc3b6665890b29833e42b260805192887cf43e820958f0a4c2724167a15d30a999f57c3ce608690b29b2f441a25ae49859e8574dc4921d3d0a9e8c79d949216f3041d822ec2ec60b630aa98754c13660c830f7e963f3949315d30aad82aec2a6615b311649f123c49315d3062d8796ccf2a16f305f98556c1576163b394a6b126106a0b3d0ae987f4c7dc21faf062d8296c2cb61e5b0af285bcc13e61df305f98556c2a760cbb0b1d8754c2ec60b630f7e89c43c0931df30bf1832ec3aa580498e9e99a5c2a79bf89d7c48f6a3bf1308350ea282d143e5daf8984a58752c169616f30ef987fcc10760b5b0addab6c38f1309ad422861e26f7ba097efdc4c20d417ae1ef71f708316c2cb6095b0b79877cc3fe60af3043587dacb8ae6f48e1c4c2cf42f4616850642876f43f3217f91084821e39b130b3d0ae98252c3a960b4b0b79877cc3fe6083b44c482d6c2b760a394cc4c54cc3b7a1fa306918558b131308350fe5855ac10768db1043c786263ba61eb30b9185acc2ac617930ed187dcb3d130a1d18017ba26d2128250d744c20d42ba60b996d98b294419f208d524b7854cb4d1315ad7a589715c6e2e9890dd44c250411a1da89dec8ab4c43d5a09ad067fbd8243e7e097f0b7f82a7c2cbe1fbf7e04b7c2529120af906238291c14f6157b0b4e8589c12f61d67133e9f6eb291309c9041a87be42ba236097b84856c410c2267d0ee487d5417a20c7b04bd85ded7ee20a7b0abd87dec2cf21647050b85d9dca11df0984fd829ec18f6267d0b4e96eeb1e130be12ffd7dc26139208350a9482dc43b2ae30970848216418b23889053c8e8243f96082b046a85bcc13e63fb9068587d2cc495e309841a8574c57b21f610579857cc2de61df3048585d2c2ad61ebb0468829a4116a08dd481879426106a173d0ee98766410b20c590b828e2242d461ea31d0485df42d660b950581829cc538de109841a859e410560c2b0515827cc3be60bf30ad582dac3c9666f904127d82723e21fbf640487be43e7e097f0b7f82a7c2cbe15d1750485a7480f5ea0985f0858444cfa5ffb063d855a414f6f40904fd87fbc2a6215b0c104c28ac2cf1fc0984a58752c2de61df30fe5857cc7c1a2bd93cdd7d02613920835041ca34c43b2a0b950a94968c43a9616f30ef987f2c2be62bd9053c720261002f5f1043082f842c22a7f10fb787c7c10bedbb16d98a6bc43f960a2b4d9882dc42de60bf304a882bcc3c9609810b84855234fe309c9041a97fec2ad20aef6dd887f2c10560c2b051585bcc13e6) (ReplayFast.packedGroup 6 0x1df339bc70ce6f3223980c19cde6446ac9fd39841a82cf540d209450aa287514168a17450f9a858d42a6a8e590f9e87df54272155705ab829dc3cee0acf066f820fc3c7e0b6f0f57877bc3c2abfe945ac8223b4273fbd90acb82adc2b5e0c6f0b378765c10de16b70627b7e24115e963945ac8783b2c73173d048a834643d3ac83904309eea42bc20c11063d859ec12f6177b2425829ec3cf6157b0fbd85df4180e08870af38785c3f4e0a170fc98cdc415a6943905d7ad0e744826ad371c8650e63ba609f51432825342bd617130b7985acc3bb60abb0539959bb9073173d0ee98c18c2efa1f9343ec8a1943b469d31193187e0c180e16071446829ec2af61f530b898341c3a8e08170efd8209c2d662b2f11a861f678aa20baefdecee764122aebd941ec66f663b3abac0f5ecc30042e7a16990f4c82664132e0cb70b178593c129e0b11591460f66180215c90588834652bb21f3f0ae483275d7d216a9051b854dd614195d98620829c42ce20ca90bfb8303dcf51b9d9c8ecac76513b28b59054782cdd83b189d98b8b87d5d83b1b1d98bd8855dd83b191d98b4b87cdd16b2160ee0eceb3643f9aced905c78763c3f1e090f064ba34639db3080104e48574df9b2d2d90fd8821c5d452277d06258592c2eba16f30ef982aec2cb60a3b0a99854f42ae632a4e96ce0a6450ca16f3062d874f42eba2564fe6cc32442fae0c370f1ba3464172dacd98f0aabd65c9b20b8f0fc78243c192ed8d8f26cea36516b20c91061b878dc172ed8d9b4b7bdd65d1b3d85922346a36610021f1705fb87fdc16021eb775149a5bc18961e4b7bac85bcc17e608610b7585facf979af598beb827dd16b21d8efbacc572576b20b8f0fc78343c121e1e8f2c5e9665dcab1bb59f5ac878dc3fee8b58f5acfa56516b20bf766ac62d67053216f3062d820ec3a7afd5912b29eabcd4de74bcfeacc574c17a6a62944cc82f6c790674bce6acc7adcb17a59970ae4856dc11eee559994aa95670ab21531135761566180215c90498854c5bcb209a8f4acc30042b920c370fcb82e5c3dae15d12c5e9665c3d6209310a98826a412aade59d72c82d646262db18d72cf2a85a8b278dac72cc30042b9215d3538c82f4db932d999064885c5c2d2e15570fab85f5c186e1e370fcb82e5c2b2e1ed70f0a9a5bcb17a15d16c2c911a4b32e1eb10498854c42c8209a905ac82555954216056a2cc21143f0a09790bc39e9242af608f304138acbbb0b30c7b04bd85dec14f6157b0fbd8579c142e176742cc64166180215c90f9fbbe642f0216a9051b854dc8912b0a0f7ccc30042e7ad7990b4c87a642c5ed218ebccc774de7320cb30bbf857bc3c3e0c9d0ae8ba08417e21ff16428b014412621eb0f9ccc3275473209ff0b77abfa4183da399c1cc87bbd75818399860085cf43ba6d6a10511875fc143e15d11931ba084180e0bf10ff8829ec18f628f9765861666515a0c9d15026e6663d3a2a6cecccfba6410c217af0588b9c651333080104e4afa6410e20c2975148fb1c17ba0c4b0b7982e6b7d339629414c9f15c6a45ee998bd78775c2dee1ddf0f9f87f3c3c2afa99047f833fc15de16ff34b77ea6611fe0cff0577825fc2dfe1fef2ccb962f4193ac23115b68a2b413860967152899ebb05330af304a59d2f52c51dc99840082724167a175d165282c8c3a7a0c5b052d8596c2de609f30ef982bcc15560bab0aad8342c139615ab0f0d854ec17760beb0ede8c1343f660a83064185a0c3c9a0c4d78148cd242bea09130ba882f24761a09810ae28248410c9e71985888263b4e33bee90fe6a2fa58c329319618c76c6618023dcd14568270c178617673b3787dec2e726b28c98cc555c14eea619044770c67b2320c910b4b87d5c2fae0c370f1b82e5c2b2e8d198f0a962f4d2de0c9d3a8c9665d4a330a63041e8327456daf61961187646752320ab7530c8783b52330af70531820f54c320b8f0ec782a3c192e1f8f0487832742c1e1e152c5e9d46456da696f61189665dec33bc51145685eb412ce0a7b055369867d3d215d2e30cc30042e7a0915580c85a643d3209970567858bc189e0d190588b486612f20c9d0ec387e1c14f60b7b06838781d0591dc198600827dc17ee1ff70adb87adcaaae28832ccb8a2b413860bc304b385d9c14f61f7b047d8221c3b0e0aa70bbd9295c51f2766ed80cfbfa416ae0cdf041f878fc16de1eaf0ef7affa63d3a0d190588abfa3dfd31f3f5bf46bfa7cca228ad47288e9447b99b7e9d93485725b7d216a9051b854dc3b2ed0a10f4ea4283b7d30c9d0bd7bafa619fe08ff0b7faeb0317d30c010ae482104188217b10538859c42e2e17f70607826dc3b6e16b70f0ab67a416220d1904648301c3c0e0a7b05bd8259c3f0e28ad122485d646419d9e98ae982cddd3d391e93a5e857ccd4de1df32fc887aec715191e9859e9eabd2c525f910541999441295bee98ae9b09a525d2083b061d828ec2c7616f304f9877cc17e60af304a582aec139615ab0a9d8592c17d61e5b0a999865c3a7a153d0eeeae5a3a5d30b11059b64ba610020b3d0ae9b2da4538e15333a7082aec2d761ebb0add8258c2de609f30ef987fcc15060a0b062587b2c135608eb0af58316c2f5615f30b5582d2c2bae0c4d0f269865c3a7a153d04309cef416821e6d0b36878942dee1ddf7bb4ba8a4bf2e098efbb4c200418920915068c85b843e7e0b010490827142f4aeb690eebaada3d6d3e02906276ada611fec068e5b4e4da42de60c5b0b6dae8a42a799369859e82bcc1296155b0bdd876f4174617735d14877743db609db04f9877cc14961deb052d8572c3b561d3b0e9e9865d72d315d764b485bdc3f9e1dd77734725a613920a770f57854a4bf2e1e1505ae85ea4111e1613064e8346416221e254e907b9a63e7e08ff057b827242a525f9705ae85ea42c261e25067f8327554d21f8f0b378245564d2f7c0d534c263c122ab2697d6085ebb64d30b110bd7749a610020981060682a341899c2698ae9ae1a5e8d2096304519d3843db61e7304f98296c2a79)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf30ff987f2c3a5609ab049587aac2fe6d4b0da62d52443addd4c58aad82d6c3eb616f30ef987fcc19161d4b0bf998a43318b621767888db63518b08010534aea243e91f0c5b1c885dbb618b17a3051c85613218b1f99069187fe3418b0c15291470316106a0c1905a47fd162be66296dfa2c28e42f46384944c47bd162bba1e3cd7a2c2d142f5dcf45a17085cf31e8b17ad45487dd1618f6097b053d855ec180e17071d4e8c98b0e8be3450fdf856b53a8a0a1d3a8c7ad173c521dd2d5a2cea74b352170710988a2b3668b306314568f415a861e345f0a2a0d15868b15ad0fdf60d163f7efd45858ea75137a8b0a1d3484a751745f21e430aa185d0c7efa155b0ead82d6c3eb616f304f9877cc3fe60c8b0e95855ac2bd61e9b062d820ec3dd6179b0ea587aec2fe6fe04f0a2fd9155c8a1fbf0ad6a8be4143a098f14568346460c5ae458fdf856b5388aa2f8fb22c790c3f7e15ad0aa185d0c7efa155b0ead82d6c3eb616f304f9877cc3fe60c8b0e95855ac2bd61e9b062d820ec3dd6179b0ea587aec2fe6fe054e22c287593f1ec458fc6b11143d5a09ad43c4a9113688b0835045a832142ff1e445850e88213488b1f114182711163f86b1055182a8114143a1f117e827a1162e7a1d870fc3829ec16f609670bf385df411266ec2d022eec150e0acf8577c27fe16102e17e70b5985c4cdd85ef8584c782245e861cf85862487b15590a089d79c2874f42a7a1f5d0baeb7304166215d3365ab78043e465c7f2f3c8f9943ac5f3858400827242ba60c5b052d8596c3cb6f4610b79827cc3be60bf3057985c2c12960ccb040d8556c157617bb06858762c3c360bbb0b25858ed3d0a09815942854cc8ede9481040082724106a15290b6a8342415d21e2104188fb1c2dca43f0cf42c200413920b3d0ae9b2a142a66476f2c279b2d42a5293050ede823f415fa0bcd0a969495c2e8267df0fa472a162eba0b2305e688933650b0835059e85d7416465e790ede82bf419fa3f650596bdd2410aa1750d642d9d442aba235d062d8296de8c216f304f98252c10360d1b0aad82aec2f760d0b0f0d87c6c1776d085047885fd46b31d08584e482cf42ba6cf050a9991dbcb09e15294982876f411fa0afd556473c16106a0b3d0591979e43b7aefa9057e821543f2a3dbcc382f6c15f60b169d7e826ec16133a8cc8ed82c5a748f719b05f228ba323d60b0c070f03829ec16f60c7b04b387e1c5a799305841a85b54fe91a305c1829d15c5d398305844ebf203fa0b1ec53a2bad413ba0b16270a93829ec16f608170bf38cdc5aa61b505860085cf5b8623e3d7c8285de41a1a500efc82c30042e7adc311f1e87de42ef2752704c687e847df1b105841a85fa418321f1104c79a4243d8a647cff02c2724106a82050ff4820641832f4056102ba8142a5217b10f8b87cdc14ee09f705fb87fdc3a6e1e150588bd0c3d40b0c910b8b85a5c2aae17d7061b878dc6b9a089728b4bd0c3840bcc0504e4608163a7a153d620282d743aba29c70eeea5013980b1f570abb854a3e80b09c90acb82adc2a5194058aeb8272415ee1528e202c2004139215d344fcb401415221e910be48337507521db30402a6be3a00b09c90ae4820d42ba6d3f905e4831a411ba48790434ad004538e3235064e82dcc116a0b6559fcab7e43d520b570f3b82b3c19be1e3f0f578277c111e7de90f62834654061b3f9a1de822c3a7f315d3066e82f4c13920bdd0614ad00496de0b65064e8777d5bf31f3f0b7f87f3c19fe08ff7cfcb27e42d6ed2e93c649eac45c19f9f98ecb8325c1a321ec50588a42845201c9f9ce988263b13f3080104e487d742eba5f9114e38758c3bba0c2d0f91a6be42a5217b10f8b87cdc14ee157704fb82fdc3fee0b010f5b82adc3d1a0ac50f0a8293410c2c230cd7cc32442e2e16970aab87d5c2fae0c370f1b8565d50020b96d17cc20d5d6720b65059a85cd4146a09350aeb82bdc167aa1b947bc85e743fae15f7051785f7c157e1eff0eff8fb84dd2e0c5b0b2d8796c2de61df305f982bcc17d6163b2e2b82d8c3f5e0a830bd187935dd42081f04308563c118a9bd8c7bcf49e410c215df0400820d4167a15d35ec8a69e5f66223b9174c90ef43a7a153d78bc85d8c16c664514c348f1a43b6615732fc882a0c2d06fba90a9983134157616bb0f5d82d042de609f30ef9826043f5608eb0bd585aac124273bd7be4af3042eca89790f9fabea312f3eb690b077c5e613920b3d041d830ec147667510b79827cc3be6170b0f1587cac2ab65d2f0595833ac17d61dbd39deb49a4189a1583581482a0c19f20b850474bf14334f387a93228ac304107632650a9e85bcd8e71d279fc3cbf1e50f52b0c10e9eb72e42a79fc7984e482cf42ba61fc90b14820cc2c66f0790bb182d8dbf72d7b9294a85bcc2bd60c5b15417e1e6139215d35ddc87f242c5208330b19b01e5e0f3083b0b1d85bcc17e60b9b0f2d8a3c380f30b3d05b18e605af72dfb98a9e8316c2cb616f30ef98556c17d67a310ede75ee6690616f30af587a6c18b61d3d2b1183373777315d311dc9f5445d321d3d0a9eb8ee42ec658230ed99210c9c2de3b9840082cf42ba6083b061d828eccea216f304f9877cc2e161e2b0f958556cba5e0b2b067582fac3b7ad2690f268253415061583054685b0411820c0505fc876cc19f2599f061882e13437309c9059e8574c3e7aacb93b7e8fb843a7a153d455c8348d16721763044a820ec18760a3b30a885bcc13e61df32e978342c16560beb7f9c82533157309c9059e8574db97216290b199d9e42ec609fd04a68b20c2bd5dcb9d460b1ce42de64ad2d65cfbce41a461763041d830ec1476163b0b79827cc3be60bf3057985bac1a160b2b05f58796c877a3ee10e9e854f42bbe09c9059e974bcd77a0c4d7f9cc2ff417ea0c05043487d43de738739041d858ec2de60bf30f2d8fb843a7a153d0aefb1ce6ba5e87a8c39ccd595b671fb398fb282b95f711db398fbf8577d0f51eb39852987dfc2bbefd38c59cc2cf41a4617631928828ec17fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f7e4a67a5611fe8e957e4a87f0c18dd8e95848ab2a543e7e0c010ae4aaa5414e216710bfb85adc3eee0d1905cea63041191aa95867fbf253952b173d0ee9875f43dc60c0f0b37879fc173a3d34e14ac7e341586a2f8fe4af68542e7ed494ee4ac5724175a0a0d056685f34cfda08ad0b3487823a92bd8950fc6a8be43c86b40105618783c3d3a9d30ec4ac20d55e8ab749544ae7c55212a1daf4eb285a3cd2129c50c84af9b9416ca1fb5043a856d4142a09150ff2a9f933e2b08614c8a876bdae2abd91064e98c9c3c1dd715859e85cf43ba61e435c8a9eabc3b461703177a87df44cfa0c7b0b3d825ec2ef60a7b0f3d855ec3ef615e7058b8285c2ece33710bbe9d15c16ca0ab50ff282abc113a1f93046985c4c2d661f730aee854f4941e3ec6dc8ac783c929262e0cc8ad885c7e929d650ea187d0c3c86155b05ad9b3242de61df30e95855ac18b61d4b049587aec3a7a69094024a3104db720b65050a824543fca4b6f058785c3cbf22ae8911ea768561772e215550a7a8563f1a9d44d50ac7855242a1fc34f628ba742d3a3d04c90ac5cfd0e89e215841a825142a8a1d45059a87855d1b29ec5440ab9055d67215430f218798d68022865620a7905611deb0150bf771057f02a0d1979cc7e056121e0d0f0f479665c452a696f500a8ca53102b176f05f7ac056b17a696f480ad665dc02befe5500ae95642b91c015d5a2a0057d5421e9d1831acd14515a7096f7f2c298c107a1db10f588ca5415a217ad1b3ab6c63cfcb9ec504e769f96131e09c9041a8574d27ca9de50fce8217417ae1ef7045f857fc3f5e0b457f6264f96106a0957063b85d7c187e16af05a2be2946c999de5857f8575d6bc9ade5841a856541732d06505fc6d796106aaf450598820055dca1e81055b82eddd4521fb70b4e8312c1496164b0b79827cc3be61e2b0aad82aec16560b6b57448fd243d6eddc1047b826b52991aee58bd785cfd3aca09ad0b4eb5b97b5121e43748079b963efe17af6372c20d4168a0aff041aaba9516ca17cf46728306565caa2650f876cb968612e2e561328225bc5cb173f5e72b53947b5291815fc46f39759caf4410f5baf48411edace58487b77043d1d8ce5e0d28577c15ee94e4ea72f09943a6d94e58aeb85cfc139215d34db2831253acaf5015140af644123a0a1d0b79877cc3c861d430fa1855ac11d6161b0f4d8316c3a960c1b0bed87aecb09e15295db29d6ed14a20bcd7b00824f48ede15330591b2a146cf9bb65d5b290245be219b65b484b0994131dab65cc62b53147e918b658be7820d5834ad265062483065daca0957063b85d7c6c9a2cc97a80675974662bd90f6b2c2bdc2bae09c9041a85cfc51d2e1a56832bd4054502bd910b79877cc3c86a3310ea187d0c7e92090b0ac58312c3f960c6b0ab587a6c1076088b0b65824ac3d76087b048e8756c3eb6584f04f987fcc2a520bcb0b9d85fcd50ca2bd95532822d514a20cd550c0833e59149aa65841a87e549b7229c70eee824f3a4cb15df5e328323d44cb0b9d6132ccb3d34618265bf888ea746345bc65f0d2aa695a0caf4650e9b9c525674aeba4fa32e1194d212a465044bace9418ada4659ed4bfa9536098465841a856541732c8653484b8194131da8659b6c8806390cb080104e482a443d220bf8e832c74ad134a0b2af032f7695360a1e431fa48556c16b6175b0b79877cc17e61d2b0ab5824ac3d761eab574485715c06232e30ab88778c639a1ec90f3a99ca3d74b080104e4820d43f620c717e646ce96d7527b2312208259c3ace0a7b0abd8301c2e0e5ba8eed2c2004139208350bf4874d47b521fb10638b80c4176e4ca93d918910412ce1d67053d855ec180e17076f526a696135615ab44d2c5bcc13e6155b055d830ec76d1e1a58ea5b86047351c1a5841a82795dd11fea58f21a4294131ddea58e9b82edce292a0c4d752c7ab4135a1dad0aeba12936d4b08350ae9aaa942ab61d5b05ad85bcc13e61df30e95822ac3d76cec4d552c20d42ba63f497652830d415aadca50b918348c2a6629c70b5d8efc56189dca584028f1451249eca5859eafd143b7a90c50e9582cac2de609f3055d875ac1876ab24c252e0295a149f8a58ab582dac2de61df30aad8fd25fe89c8a58b919a524100a17990fa874297414a097ec852c2e741a32e230d052c2675ba0a2498c052c790c488209670ab38759c2ece0a7b0f3d855ec3ef609fb0af382c5c2e0e0a170bbd8cdc42f9e81c50b9f8577c15ee9324d592c20d4167a15d3045aafd143f2a9988c992c263c106a0c1904f2ac095c24a091d18b4b34951a4a99c54d6273497958a0aeec692c2724106a159505cca4b15b662c8b1066a82b55e24a89250b91937e416e20949353e854a3124bc3890ab17c4961476c7910ef987d846f25e125841a8574dfe8a1df305858752c1196092b0b95832ac2cd60b6b051d87aede04aea255ad8856541732c8b1056a854cc2e46b4450ab17a896100209c9041a8574c11f2f425045a8335415aa15290a9982dc411baa8c505348792c11a20bf30fb087d050411f42584e4820d42ba60b950eca854cc2a5225e50eee875a5dc62d2b10678aaec5818a87b115ec7c09662d2d9c4d812cc5a5958afbc5050ea6b14153e0aef4ce282a4ddf8a7c0535a17bf1613920835469885d5410721f950bcab3625131215290b7982c259961fbc5ffa2877cc3a960b6b0b2d828ec3d760aef7ce2b6714106ab5b141e2822d416aa8dc4c1e2c2724106a15d30fca85e542a6615290eeeb14c31b8b09c9041a8574c19aa0ad50a94854cc11baef4570c47e7162cbea9c56ce2c25fd338be5d1066287fbb538b09c9041a8574d6b628d310baa87e542f2a2ed94f18707165a520b6ac0e2c2e74daf9fec5c562878f442923f48cf62c78543f8608ff7d8273b164bca9f510a997db16112e158f0f87bab132d8b1dd30ec387e1c436ae845053d82dec3b26ff84cd62c26b412fdeac586478283dd889cac598b4af143158b0835060cbfd1444921e3cc962c556c16b6175b0fad85bcc3be6) (ReplayFast.packedGroup 6 0x36f904db9c7743c2adc311f1e8ba439beb0cff52fa85b5c3cfe0c7f475087855c829a5f5c2fa823fd93e985f58b9e8774c3dc615370f88878543f863d34e4fac30042b920cff0f0a87f0dbdea9ec50ec885e5c42ea96c54b6a9b143bdeb0cff722267bd62bae09c9041ab33d417720b450f9fbf3d565ea0c290e9b82795d4520c4b0b2585bcc3be60b9b0aad8596c14763f4976986cbd619fe9d6505298325c3f1e0b370ec7aa253f9eb0cff046b825dc3aee0cbf0adfbf25399eb0cff427a855d411ae09770ebb832fc2b7eda1504d7613d619feb0f5436a85ec43e2e15770ffb82adc2eeef0f58f88a7b1361eb1f3f7bba8775c19fe8f754fba85ec413ee1ff70f0ab11133eebc6d5768887c442deebed4c7bac2addcca9f7758b6b85ddd76a9d7758fc6badd32eeb0835060c87cd4112e0a8f050787c3c2b1e160f5a9a7add71aeaad754ebaa0dd59aea1e0f04d78213c156e15970b57a4d5306eb0b190b4b8333c3d9eb674cebac5cfc2f9ec294d6bac2c74131dcd7585dca55d31aeb082f045f997a5fe6a158ecabac7b1574ea15df0400820d419fe8e75064082a04192217170fab85f5c3c6e9955750a878543c8615450ea287e5c172e58bd34b7ab9d410c2efb4d73ac33fca292e014c73ac5f3c2e7eb675841aa6555d42a15430ba182cd50daa73490e9b6e9d6106a0cff050e82c74192e1f8f05478283c191e1f0f059b8763c3c2a60bd43a29d4642a8a1d4506878243cb17a5997500a8ca554a31b475c63087e342b5ab07577da82c642d2e1f37066787b3c145e0b2f0627a1b5416220b1d0b076c1d61a2a1557053b8233c11be17df0b1f87abd0daa0b11058e8223bdf6beeb50ef0828441622a3b573da876fc17fecdb4f3daeaed42aea1f570abb85b3c3ebe0abf054782c759aa9abb5e6da85e742fae09f7061782f7c197ef9b50ec768ed619221f170f4b8755c11ae1fd7049b8325c163a86d4e6daf46d5736a17b10b8b822dc2cee1d770afb8203c166ef9b5858eb5553736b0c010b20831ec2ef60a7b0fbd8579c2ece0c9d4f5a746d63ec61e370ffb874bc147e15bf0eff87e3c163a9554cf5ac33fda981eeb58ee9833fc2b5e09af0427859bc156e15970fd7822bc3e5e1d97053785adc10de16af6a4a82874163a1e0f048a834653a6215e13dd49212c18f6167b04bd829ec3cf6157b0be38579c3c2e0b470b838285c66e2d8b50fc982b4c2e2616b30bea8acbd9e89d8b58ae485cf419fe177d1f168224c3ffa15550639825d43dba2550d05ac33fd6871c0b5d698bf513016b98c117067fcd6163a9954df9ac58758529df358ef9a8a033e6b0a930f047bcd613520bf1367373cd6db72e6e4c79ac29ec2af61f270b9393ceb2e6b0a0d05d6b7254159a16dd0f0499fb3766b083b061d85bcc13e60aab055d856ac2a767c78d99ac28757a6a0c8f058e824fc3c2a2b6d174ea7b137a6b1615569a824fc11229ec4d69ae70c4515ab99955a28c18b6a6b08350bf4830642e6a173f7c9a714d63d8a8014c29ae08d4127df935fe1a82ee411fe1ddf471a854dc3fee0c0f0fc78f6a412961d4b0b79877cc3f96083b0af982d6c7e92bf890bb1bce0463aec234c71ac2bdc7b52094b0ea5b86942de61df30fe5820ec2be60b5b1fa4afe242ec6f38104308c75c19fe1dd70b7bb08d42d1e43095672708d6d212f440c11ac5c458dc9fc35f21a85ec43e2e0a7704fb82fdc3fee0ab70e9b858541622ec4570a2790d67b52094b0ea582d2c2de61df30ff9820ec16b615bb0eefa3f54106e1df704ff85ffc3b1e086f0f6282c442c2a9ec5063f8fdf57f12f0c11cd4bce631fabf9d55aea9e724180215c90529824542dfeb3d50538859c42fee16b70fbb823243f861ec505ce9d1f367abe3d5051bb5b542dade3d5f6eaafe243c86ddd5067fbec15cdc9ddd5853fa1d143b5dedd5867fa3754173abd44c6eafd1053d8ac1d4daeac325c166e1f8f05c78783c2d1e1e157b627e7563f1aea151fbe828757f12098f048a85bdda3aa1d977a207475616221dd7067f85bfdc689c1d5c3a2bd10303ab0ac367889715b7dab1e43476a85afc137e0bbf3c07854fb1dabbb55067fadb562dfe9ec4eb6ac2e75f3f196d585628a853cdab1f770a9fae5538dab0a8f74aa61b56180208350b9e825142a8a1d4505a2a33542d321e9904cc8265c196e0acf0b178253c189e164f6914b335456ea0b1149aa8583b99ab1e1504bc6335782aae3555c6a85afc137e0bbf0ad782a3d26aa440f0a9f6e3562b921dd30eebb9d54192a1e950f3b820fc3c7e1eaf044782dbc3bde93550b6f8785418021fc31baa9b5bc7b9a09310ec3829ec18f6164105ac8cbc3ceabe65574aaa4d5576aa1e156daa6ed563eeeb954edaac5cf43ba61fc359aa87b8c181e169d1e9a6cd562dee0cff4f6264d5768029954f1aac2185e2aacd556aaa8765c192e1f113d5785b5c3cc69954e6aac56bc151e3085226ba6553aaabe6554aaafa554f55e1e634caa8dbe43e22b955853f879fdbd2999558fc6a8be3d2ab1f8f059b82e3c3b1eda14f8aac7abc111e1f113d5785b7c3cc6a2f8e0aac3125bf2a1f8d517c8550c3c861e63048a8a19560aa1f3f532aa34841622e6558b37b91534cab0c010ae48774d58aa9455064a87a543cee083f059487abc16de1def1baa8277c4faa229523248c79412621d8714ba829ec16b2292cd62ac5cf43ba61ee30607859bc3d3a3d34ca2ae1155c8ab0c6f0b5b821bda92984558600857241a32f3990538859c4195217f70f4e9d1f41191b055860087e04146e15370ecb8215c2f2e0b111a5ab4283bf2b0c013ce4b5e543f0215370b6b8765c1a32bc28ebcac2455a72aab956dcabfa542cde1e7f0fe1b2a53b72b16bf0ad7ace542a7dab958ae4832a42d6e1f7759cac7f0d1d29d3958f3b8337c3c7e0c010ae485cf43ba60a63048abfa54192a1e95041f87ccc2dbe1eaf05b7877bc173a1fc3068caf4847b9a375536b7bac143d921d8705c3824c414f61e7b11ba831ec3dce0bbd0b208268c5cd1fe95cf4a829fdbd2b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ff6d366e9b7b05aea14ed36c346411feca6cf536c20d43e6af3cce536eef35a4da17af067fbef33a4db0835059e833fc17720b4544d687fa410321d350b9a9f1a5c8da15bd0bab85d7c117e85350ad6ad4d3c8db0801059e87dfd10da1f19044c82a5c2e6e1f4f043c8a5fc7b51886d8aebb0d14139215d3067fbe4d43e2a0895063b820cc15beeb396126828753a62dcc9068faeeb5698a0b9918548c94419c20d230b3c883bd7359bbad8f6fb0ce506721d6f5cd6827cc1056ddad7ba28c98c180e1607053d855ec1a0e1dfb0f53b98b3bb5b0cff04309eea414f245bb063d87f64173e0a7b062992df4852e0ce70af3826d53359b9ad8a9d8584c4dc599ad8ae4833fd2a621d89779a626b6106abead05eb820bc117e087f6016856b4146a09357d9c6fab6106a0cff0be7b2ab43eca0ae55356a14d42e3e1f9f0ad6a7a253ae9a6adfd568577d085a1fbefd56c33fc15ae1657062b856b53d12c294e556c20041392173d0ee9833fd565a0a81054885a443d2209910f1485f2414520ad759a6ba0b4f8d215ad614a8218418227ba9050e831ec2cf6097b0bbda74c5b9920a7b0f3d855ec3ef60c5706038221c2c8e17c70af38785c3f4e170705238285c2eceacc919b882e5d416a1ed758649849414e616b30b898555415a60b830bbeb62d43ffa0a032b3c6acb63f7e0801041a82cf419fe15ad0561a75d4143a161d5216875d42eea09770baf82404117a16bd6e6485c7ca5c2f74573288c98c180e0a070b03829ec3cf6157b068385d1c138e0817048b877ec3d4e1dc519b8bf0b43a7e28934316b98b42ede1f231cc085654e5220c3b045a82d4413e6bb350ec587bc3cc5b0a63041e85b151e89862d8ae9833fc2ad6176b0fb585bcc17e61ff3055d858ec12b615330bb182d8c73021623656485dbbf85b0835786282e65aba216b506629ce0c17de1f9f0baa820e594a2c1c5043c690b7085a0c772e4b610b7669a0861057b9515bb05b0a1d6026660b7799a1faef416c5b14198a0b975b5287e5be05b0875048c85865ae9a16114784680b62b5ad774e016c27242ba61f9d042e87bdc105e08bf0effaef3410fe15ad049e997a46e2e99550fd7828741622c04cfde6c2c458a69bbcd8b88b5d33b79b08ad067682bb413a29f34e5e6c5c44122ad04cf9e6c20d4128a15450ea282d143f9e0c010ae4b2734188217b10f9485c5c116e16770ebb8303c2d6ec5cd0f88878542d3ac04ce2e6c7ddc2b5aeb75436a831242c2a0b11050eb1a33939b15df0be785cfc180215c9796687e04192215910ec885aa43e2e15370ecb8215c2f2e1e155d66af0a43e220d19064b833fc14a6d28d0fe187ab4c7edbacd867f85b5c2b5aeb75436a83124143af9f8f966ed3343eae17d70f1b8565c3f2e0b975e6687855b999bccd867fbc3d3b99b0cff056b856b59aea58bd34b782c452029b4cdca668218568e994cd867f8294d919a1e15048a99eb43e5e15af7e06826b42b5ace60e466c5bfc3e7e0cff5fa6827dc10dea78d4f62a2e34143a15ad436a6fd3619fed74d53a682adc2eee1eb734b7b70642b5acd74eba6c33fc3f1a9ec5737269d37d69a1daf0ad6aae35a51a0a1d66c6b7633d69b0cff53c6b9054143a15ad55c66cd36106a0b45064ebf533c69b9d750b6b82b5c2eeee6d4fea6c200413920cff55268324415221e910aab87d5c2fae1e37056b856b5d6ea82657ba28298c107a0cff068cb732464c60c5706038281c2c0eade5053d879ec2af60b9706838205c190e09170efd8209c3d4e16c55e288cdc42f5a15c90ee9833fc652a6ad375a28acbc13521d330bee857a440d9aa4d857b8777c11fe924d0fe6a09343f7d924dcd6287efd03aa824ce126c56b57e69824d841a856b4a8ae9d750426a9a25d6ea0ae50fb298d9be89b08350bd885c5c116e16770ebb85adc3eee0b450ad69515d816a9d750426becc503aa6aeb0572a9a23a09b1f8d0b7b833fc11fee6e4e026c57241772a78d0bd8822a42e2e08b70b3b857dc14a6978d694687b158d19978d84d6856b55fe9a78d8eef833fd3d8a8b8d0ad6b5dd43d8a08ff65c66ae370daa9d44e5c6c33fd80298b8d841a833fc18fee7e5043f82b7c127e1ec543a2855143a8ae414eec6c33fc3b2e086f4e988783b9b1b173d0ee9ada342dc61ee304f1832cc2a6e0c0f0fde82ccc3f1e166f0af78787d0bea5443482c87f3464c60c0705038581c14f61e7b0abd8341c19f60c8706138569c14ce1dfb0f539295ca0d1b68d8ae4833fd8d1ada8d0b54be7e38d1b15c9067f832a5016a16b6ed46c5ebc19fe9ec51456bca34f5f2e414f946f5dd41a32e650e946c20d41892fc0d05dc82d1413ca1ddf04e4b5dd42e7e9d655140bd4057b223f49050e824743be616f30f2187d6c3a960b6b060d8246c2cb61ebb0ac58312cb09e1ff30a9485fcc2ad22bd90598ba83543021eb30fe7857243ba61f3f4186aac35ae1a0c5d041b9597bae1b1fbf067fbec3413ae0bad5d86b9203f61b16f76d866ec363f6aa0a4ed86c33fd9e6a1fb54ec06ac362e7a1dd30b7187b8c196615370f3f85dfdae02933126ca60c362dfe0c010ae4833fdf21a0a7104b8832a43eee0cf705d682834adf60a150ff285eddd5020876fc86e64342dae0c7f20dc664362b921dd30531833fc17c216114b06831742cba1e5d041b855fc4cfa0a0d05d6831ec14f61f2704d385b9c115a1f2d19ba857442b45960d8eeb833fd9e6a267d2ffdbda0418f6097b14c4a3cd3d41b09c9041aa2944116af601049e877742ed261250aa482e55950a09f0fe06c33fd3fea940d0aba8235c3aee1ecf046f832fc2b7eeff504d7650363bbe8ff5050e85ebc3c2a1fcf4630820d5401a16d70f3f87ddc18fe153f6eea87b142a8a1d457bfa680362dee1dd7067fadb542dfe08ff5dfa67fd63bbed774f7faeccd5f9e9aff58ae4832a53bc18ff58fe7a7bd3efeb0c010b9eaefd5e7ea16990f4c826642c9eb22904a76efd61802173d067f87dd411ea153f0fe19d49be7eb15c90b9e833fd9bea0ca9060787ddc3b6e) (ReplayFast.packedGroup 3 0xb650fda856d4142a1fe56b7285ebb89db9775501685f3d41da0bd70f7b857dc117e1dff043f8fb842b1ebccd0b2db7cd43f5da0ed8aeb8294db6da9f6d04bb85d7d76d99f6d841aa1db418ee0a3f0f8782b7d799a16af7a80827942de6156b1b2661db615eed28d04c76edb7a51a0c8eedb6c5ec42e2e16770afbb4a34166d8b6d8600857241892c66d0bd8829c42ce20ca90b8b822dc2cee1d770afb8303dd4da0cff068cb85b43d5a09ad0ad6833dc3eee1711048a82e7411920c070f038241c14f60b7b0fbd8259c102e15270ff3b3143c2dbb5350529824556cda8e6d0fbbb39b41772e34d050ebd1339cdbba6d0b5b639b6173ac04d65e66d9b610c21711058887ddce36e16b6e336c294c122a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ad0ad6876b42f9e15d70fbf820d513da0c1904c7627b614a616f70fdf8577c2dfe173f067fa0bb44cfa1611063d825ec2ef60a7b0abd87dec2ff616270f938269c2bce1727050b85d9c48828aed19b8a6b1419fe169d36dc828552e698aed8ae48774c18ba165d0f2e855fc2d3a0a0d6de660bb6131e0af75e66823fc19fef02d484ab5d34143a) (ReplayFast.packedGroup 1 0xeef87f3c3bae1f3f057f820d516dae5ed05a287cd5d4daa02d0afb877fd305a087ef2f6f13b43d5a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 145, 193, 206, 213, 215, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h128, h145, h193, h206, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R2.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b72 b96 b103 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1ff06ff417fa0e5c03fd877f0197434ba025c1c5dc18b81bfa045d0c2e042ec00b83f3a05fd07ce03cef0dce05ce80e7433f83b3b06ce02ce866741338033b87a7027f403fa069c1c9d8327012743138113be009c1f1d038e86c707bf60efc0b1d018e8747014770c8e048e804743c381c3b030e050e8087070778307020740dfa1fec07ed86fb02fb407da1dec19edc13d835fa01ed03760d76c15d805da1cec18edf823b003b415fa1f6c076d86db02db406da1d6c056dc05f832da016d0f360e7ec1cd80cda1a6d05360136f0e360436833f400d83f5b03d60dd682eb407583b5b836b016b4335a09ac1ead81ab013f431f8355be0aac02ad0e56832b012b618ac08ad005687cb03cb703960d9682cb406583a5b06960296864b024b7804b078b41c5a062c1a2d828b008b4185a042c082dc005811fa1fcd07e603e6c3798179a03cc1dcdfc1b980b9a19cd04e600e6c3d981d9a06cd0d660566e02cc1ccd007e87df0333604cc18cd07be82330033781d306d34169a034c1d4d835301534329a094c014dc3c981c9a064d0d260526c0498389a0c4c044df0c260426801343f181f1b03c60dc682e3407183b1b836301634331a077c1b7d8263006341d180d1bc3518151a028d0e460646c0918311a088d00460f86e0f0c070d0d8682c303436050c190d04860086fc3c181c1a060d0d060506c0418381a0c0d02060406e000c1ff507fa81fd06fd60bf40b7d06fa02faf01be04fa807d43de83afb06be02be865f419e809eb825f063d402fa08f40f7581dd06dd416e806ebe1d740d7502ba865d079f601741e75033a869d029d7013a0c3a821d400e83f6b07da03da86ed02ed780ed016d41d6a06b40ab580ad072d4196a18b40e7dc1168016a0f35039a0d9ac0cf8166a03341d35fe0d3405350c9a824d004d61e340e35031a869f068d7053e051a808d404f8186b021a0c1a800d43fa81fabc0fa837aa1c7d01ea06eac0ba833aa09d5063e023ee187c087d003e87ef007561ed40ed5036a0d6af82b500b5439aa0cd404d586350235401aa1f540755c36a816aa03550eaa02aac32a812aa0fbc07bde01541bbd0f2a8395019561a540a55012a871503157022a0c2a8215400a83f2b03ca0dca82e507657e0d94099500ca83a501a561a940a95014a872503257024a0c4a8225401283e2b078a038a86c5416283a2bc1a280a2a1915008a0f0ac0c28342a02150e0a060ae04140815000a87f901f961be40be501f20ef2f83790179433ca09e401e587b903b9435ca0ae40ce5c09c831ca08e5007207b2c0ec816ca03640d65e056401650f328399019961a640a65013287190319702320c32821943f481f4b0dd205d280e907697f06d202d282ef43348134b00d20f5283a940d48354b82a900a94394a0ca418a5802903c940e4a0b240325e03bc1d2506928149004961e240e25031286890289701120e12830943b781b7b02de0cde87f103f17c0f88378a0bc501e20ee2c1b880b8a19c504de00dee09c401c50f6283b107af606c41ac505620162f075e006283d140e88368b05a201a2875141a880a8b8251005143c8a0844004587e103e140f080d7bf04c200c286af41d08157b015e0e5e832f40908310b802101c14360a04bc0b0580c1074140a08320bc12083c0a0e0503020d02c1408040a1c0506020c5ee04040005045e802f03fe607f81bf905fc01fcf837e017e433f209f801f987be03be40df21af80af9c05f039f20cf9027c0c7cc3e781e7a1f781b79e0d7805790cbc825e005e61e780e79033c869e029e70e3c063c81cf430f010f3003c07dc81ee06ee7fc177007721db906dc02dcc337013720eb9035c0d9ee1ab80ab9015c872e032e604b818b9059e822e002e787ce01ce4367203381d39878e038e414720c381839c107000720fd903ec0decc17b007b21dd80dd9f02ec0cec8276406783db3076c036c86b6415b005b387360336409b218d808d9803607d641eb00eb3c36b016b203590eac02acc12b002b21e59072c052ce1d3c0459042c801607e660f9807990dcc05ccfc07303b320d9902cc0cccc13301a7a053d0d4c054ce02981c990c9e824f03266013c1e3d071e86260026787c603c640e321b181d19834601464323209180119c3c301c320619050c010cc38300c7a0c180819f000c0ff483fa40fd037d305f401f4877a41bd00bd3867a027a403d20ee81a3d82ba028f439d0047bc09d031d208e900740fb4c1ed00ed20b6906b402b4e196809690f34870f029a602681c6906340234fe18680869003487ea03ea61ba80ba901d4836a016a70cd400d487aa41d500d530d54055480aa409503153c115001520f2903940d94c06501a52192904940094e1e280e290314868a008a61c280c2902140414f800a07f240f921bc80bc980f2077241b9205c819c9c13900d920ac901640e64c1990099218c808c9e00c81f4907a481d206d260b4803490ea48352015270ca404a483924349014930e24061e811206127e084800490fc483e201e261b8803890ec483620662704c400c4810f40d10151301440e44832201227802207c240e121b080b09814206424121201081e09c30781c12083d03040d04c141004121c080c09f02040404800243fe01fe303f80df882fc407e03be3837c000f40be219f01fdd87bc01bc435e005e3c19e009e20fdd00780fb8c0ee036e20b7101b803eee1d700d7102b8865c025c601701e7107380338ff0d380538871c418e008e30c38003883ec437b817bb80f701ec437620bb003b1876c036c43bba19b009b1e0ddc01b102ee867706ac60ab002b10e58832c012c70c5804ee8077401603e630798039886cc02cc7c06603dba1d3100980718c0c6034620a3101180e18e0c3004310418800c03f4607d01bd105e801e8f0ee806e88674413a003a30f68076881b4435a015a380b40734419a204d018d1823403b7401a03ea3f07a803a886d4416a01aa30ca804a8805441ca00ca386940294404a21c500c5181140614410a200501f91e0f901b9105c8836406646099006dd0d6e82b700b770748034886a4439b81523066e026e80a407247c19203122089100480f88c1e200e221b1105880188e1d1018dd06888237014461910091100880f08f0508010887044182008230408006e800443fc01fc381f806f8417c203e01de1837807d740bc033c3f827807b841dc21ae00ae180b80738419c204e018e1c11c001c21f610db005b0c06c03ac205610cb004b0f00b00f30839840cc034c3053001308718418c008c3861803d740eba0fa007a186e806d7417400743e1da00da102d086680268601a006a10d5082d702a8701500e50832840940314301ae005087c803c8781c806c843aba1d200d2181480648402421e200e21c0c4034420a2101100e10c1840084208200021f87f003f040f8203c00dc18170007041d820d5c055dc32b80d821ac105600e60c1980098218c008c1e1f400f4103a086d002d061d40095d06a081500650704a00f2086904148004830e200220861002107c00803f020f810dc005c0c07001b0201810f400740e06801a8101408720032060480188104400f80f038000ae834040a00320304800080878041c000c0386800280404021c001e5d83000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbc91d4c7d443f8a16850f428355417b139a9852e82e4a53531ec9048c82c6417513ea9860085aec3d760adb0f6d8336c2e8e0c410406835441a5934a98b648346c16361733045985fcc1c163a290b9487e443cd13b29846c827e2565309a30f518230c158639289694c5ccc3dd60a5b17e44e4a6147a0b1305118388c7c530cbd1714c2e4c1bd6262985598256a745316c9061a87fa4103217289e14c5fcc10160c0b0b9982acc13660d1b06f58356c5f930a3d05898268c3d4608c3056188f26197a0c2305c94b7262dd20cdc9ae4c268c16f2171b05598262a639317330b4582de27d930b211fa04bb26186a17950fcc82ad413960bcb0b9982acc3dd6098b1fa4879e271930d131464cd5242e3530c98b998272a419337d104e54fd26147a168319444dd2611661eaa93a4c7f0417013b498b9485b4417013349950487baa46930b5505b44f52619d609131aa4c2acc3f3525499b3885c1272930a0d05e04a5263e3616b30575485263f363e498559833aa5c931e79061082de24c9317550f424e926104a09f89524c7bc41781324986008de043d913c49859982e0258930cc90b5087eec15b60d3a9424cbf44173530498400828f412720e39065e82e0477130beb15c4c26cc3d6533898400828f417020b330f5985ccc13660db30b4582fac16c20cbd062c82de24d130cf10b788ee025513285105d44ca261b060cbc9144c7bc418813c898f648332415921709047882ea251131f0905d44c2261cca2e5104894fc262e660d1a9784c7eec10f60adb0f6d859ec14762c109184c2a243e3a0cc89684c2ab43ea216b09284c2e8414c20b809484c5b0c5ce238c09084c38f42e4609bd05218209c15b60d269504c5ccc3ed532098b6c82b64781309bd04dc83102681317cb04d185acc3e352809861a828f41832091d055a8272c179617cb0b9982acc2d661eeb0fcd87c6c197a091314f8c2ff43d4531f186208254419093ef18b99822cc3ed60d6b1d78c337410792af18bd083984170122f18f8d82ad42d6617ca9a78c2ea43fa23a509c78c8e04144d28f19338835aa61e30df105e0483c61c7a09bd1e9887b241c7a09bd14d88309c144e17d10f6d8376c3e621f0704bd82d443e0a22509f38c346c13452e7194a882c126ce308b30425499c6116609ea9d38c2c1c1bb60e3a9938c7b242d761ebb056d87b6c2cf60d0705d485d5419092071856e82fa27f630a3d0fa587bac1cca3bb185f1832f257630d4b0fb58326c173608a5061e8344c173a0ce294d8c30041c7a08d9066c8bac6188236b184de89ac63fb6083b04934aac6180217230f6e82be41bf60bfb0bfd82b6c3db60ddb066d859ec1476177b04dd87d1c52620c410be88d4c27a6316bb056d8209a6a631f31055887d442d592931860087b242e461edd04a88b0443e6216b106e087f442d5a0ba9061685d5416d124318baa8261270631ec90f9887d1416a217d505d44bf46197a37d18b9987baa4fa30d1306528af462f3608b305a548f461666173306d94b7461c0a09050b618314273a324511a684a74617fa092298e8c30043d92082705138249c15b60ddb041d85aec3f76097b0fed8cd4269a30c010f64837ec2ff61ffb056d8376c2fb60cdb0b3d826ec14f63351862083324159216c113284d5461bf61ef892a8c24141346295184258c54611660b1a90a8c268c7ca31fbd06894b9463e96173305cd4994611e220109d28c7b242cf617071128c2ea42faa0d449628c209c15b61fba9228c37ec6e822851856d859ea60a31ec9065c85f443df21f31138882d44104e0a27056d8376c3f76097b12c8c332473230b0905d44a646180216bb04dd8f60415b60ddb066d8209c18f617fb13888332415921ef904e082284188128918fde8328a61230dfb057c482463d860ca29f88c2b6c104e27109b88c26e413792711871e8310c108609bc9988c30d4147a0cbd05fe8244c182617e506714a44642221ea29888c346c3d452111851e82e341b1a16f50bfe832f274230cb90f7c4a84615b60cda9908c28f419061e83065e4b0463d92095105e087cc411e230118fe882ea240230ba904f487cc25fc316c9058982a742d3a1fdc95f0c332415921f09057882ea25bc30801061a828f42fc21fe11c4085b145942266105c082ccc3e660cb30f5985ccc11660ab304d982c2c2d160d2b068d824ac10160beb19508da84115a1f830f518268c72c2093d043e85c347e813961861a828f4197a1ffd04bc835e41bca17589330c2004147a17e10ff08e20459420b810599832cc3d6617330559826cc10560d2b068d8202c17d632a1045687e0c3d4609a31c608230c6d420cbd0bfe8fd041b1a1fed05fa4da862d920b1304c98364c2e5132a18b64832fc18be17289650c2004147a1e7504ba85e7c1bbe34011fa085ccc1a55372186008a48415920c7b053d8376c2fb609bb052385ac43d821f4c9490c30042d820dc11f10c5ac447821f4c9b10c7b242d620ab10ba88c88617a20ba89110c30046f820cc9063d829ec1bb617db04dd8291c15621f210ba64df0618021721065082ac42e9a23c184dd8f7061bb60c4696e0c30042d761fbb055885c84199131c1866d8276c15b60ddb0b5d87eec12f60cc9056487b242d620ab104b4827a4175138c18f9685b0c134530c1855687fd43e993f41845687e0c13193741860087b242ff61ffb06ed85f6c13760a7b066482b242e420b090f98825a417513e41844485ae419920af9053d85f6c3ff5324186a885bc478830ac9071e87eec10f60adb0f6d8209c147609bd068682f026f030d510ba88ee0618820ba904ed88e061bb6097a9ec0c38f42d7609bb056d8376c104e17fb04fc82be41a060c4304de49a061c7a171307218350c150a0b6e9e40c30043d9217110f8887cc2710308010b64834bc2e5e16af05c085ca419663b0185598202a56030e3d0bd28269416fa092504de82a1c2fb60e269480c38f419b60bdb0fed82b6c2fb6083b0b4382a1c124e092504de82df41b493401840085b24166617f305c0830fc2e51) (ReplayFast.packedGroup 6 0x1ed906204e956186a1783040a8268c51920a12962ac336c13b60adb06ed87eec12f623091fcacac643d912f958f48834c26f2b0859052c82552772b16e50bca82ad2672b0a1d05c18268c51920c129acac2994186d2595871c830e413a92995924a820b2632b3a1118bc4865611aa0ab49f4ac27642de20ac9134ac31ec5e122a9586ed826ea652b0b57060885b5a792b0e47041d8201a692b1ead0636492566e920b1a9c4ac2c4c1a360b1b0b99822cc14b6175b0fa982e4a762b37d119084ac5610020a3d0f3a835d417992d158b64830d416261f15044a82ad2622b080105e687d0410592e1586d38214a6c2b0939051c82752742b0c35042a82292642b092505d2488561b8a3d649e0ac238c3ea52c1598e889c42682b080105bc879e41842301584b082e02402b080105bc835e41a72093905c0829642fdd33e59fcc82de44db20e5904aa4d79618021ec9071e82dd42eea1717065b8217c17be093f0b9f82d34123a1f87052385fdc15b617db0b8c859ec14f62be09072c38f43f760a7b056d85f6c104e1ffb04de82ae43df13d65845c87be25acb179106824d5963d92082706138289c15b61edb06ed85aec19f6097b151282ea43d120be89132cac941c793c658600838f42fa21fd114d889a942df20e4513d282834181a2eb093d2cb69415b609070fc38321416621f4c96d2c30043d920cdb0b3d831041752095106f88321474e20bc09352c30043d920e3d06fd82fec15b61edb066d859ec104e0a3b062082ea4137a095107068c3c24e4b081106a74ec9611fa09849592c37ec100e0adb041d8209c1c8e09bd060682d32524b17d51f124c49613f237e906424f896544a0ba89712c26ec4c8a0ddb055c8f7a2544b29a905a887cc2444b0c010f6482d441752167b0f3d825ec15b61edb06ed837ec3e0e09db0620832e452f216f891e2cc8447e920bae96e2cd5647f323be892e2c30041c7a30c10fa685d34137a080d0646831024d8b09830541832f2558b1edb0ba34cb161aa61ec29162c26ec4c8a2ef906ed826e47bd138c5871e859ec12f63085056d8376c1bf60a2704fc87be419b2371091a2c38f417861f7d0b424d5163ea223b892a2c59ec610a0adb065c8d542428b0adb06ed85aec12f62c849322c38f42d7609bb056d8376c104e17fb17c2826f2488b0adb06ed859ec13762c849022c25742da53f8590a4820f25f0b0cd904fc4de1618d61f6b1ac24ee1616361f1b045985acc14d60aeb1ac2c39743fb925858ff18284a730b3e510f614a6161a3634050b998fce27d0b0df105b44ba1616d2087b1342c7b6c2ef53a858f6487d4416a217bf072f82ea2590b1e7f06af82efc117e288594d48b422610b0c010b3d825ec15b60ddb06fd8276c4f712b05851e85d0c79f209a29e82c2c4c1a3634050b998217414b60b929882ce8a4107921058fa18f7e27c0b0c35058983314196a083d0be98c81612460b93070d822cc1cb53405868d87c6c2e6616b30bf982bac74520c3c97fcc260c3e860ca293fcc31746b313bf9842e8330c187a294906514f7e6130609a296fcc30d4196a3a2918fc87a8a53f317330b794c7e67e1217f290fcca82410793ef985a882ea25df30c010b5d826ec15b60ddb066d85fec4f713cf985de87d4a59f30b130bc58312c14b60df905c98388c10893f79846685ccc19553779860085be411b20c41066d85b6c15b61edb0b5d87c1c3e6229798f828351262f309f90f7c82ae453612e798600837ec2ff60adb06ed8336c2cf609bb1fdc4b1e63db61ec69a3cc204417bd24798408836fa70f33211048e8c1e63dd62a09061e4fee6188229a904a887cc24f733b2906204eee618821ed904de4cee6102216b691dcca6a43e613db9840885f843fed35b9858a828543ded39b98b6482c4c10ba0c5d1c2c4fae619720c40975cc7b6c1a0d36b9861a834d4146a0d64955cc27f4186532b986708280411c13cb986d082e0259730cc305c94d2e61cc60d1c925cc79cc1c6138b98b64830f410d20948905cc5d1413dd3f398b6482c4c2fe60a5b1cd485ca256731ec906208336c13b60adb06ed87eec12f62939944483322627317f50fa6484e62fea0d4c9f1cc30043d921f87052382b6c2fb60cdb0b3d829ec4b220c409a1cc2ccc19661eb30b9982acc13660d1b04ad82fac5f9127d9840082ccc14b60b8117e487f0447312dd98fa682b244bb30a471cecc5f6c14f529d99314832ca63b30c1d1db4830f42f3a36d99acc820f24db30c35051e82c4c3fca3c690b9985a2c13960d1b05bc835e413461ea3063e87ff415860c05065e82ad41bd61fd3148c4f5663f0e2a1106204d566183a3a9892acc2234188139598fb582bac2e6616b30f758296c3e363918932cc30043f0e0c47056d8376c19b6167b04dd8d884188138598b9482e4c181609b306ad4fe664a12080097ccc5ca46f333b0106f549e6614460e23065e85d0c1725239987188f666113609b306b94d6662d920b130bf98296c46d2172890ccc20041342086105c04da6673220c40934cca14453513a998b6482c4c16660cb30b9982acc3ed6080b04ad8eda4187a083d1f8cccda42e512f198f64822741a9a2319158cc38641a320ba8918cc300419920ac9065088a224a331fd3055a4e46664222fc8948cc2acc12b60b92908cc5e747c3317d305c94b8662e521e7104a4498661626081d19088268c3d463c1986898244c68330a5304e982e4a70330801060e825241c920d710ff882e026fd30d070f6d82fea77d31f6b0b9987bac7e9222e89ef4c5fec3df12de98fb582bac4bd317330b5987bac14b61f1b17e44fba61c920ce9041e4dba6180209f90f7c82b642d720c409174c28f419d60aeb055985acc13161f1b06bc82de413461ea30ffe89da618fa0cbc9db4c30743f3a0c3c99b4c5e7446d308dd05c94f5a61ae63a6896b4c20042d921eeb06f582fac2e660ab304d9879cc10161eb31d34c24c41a62169104c88ed2278d30801051e82ccc3dd60a5b17e485c6c1566098b05bc835e410b20c5905c08cea61a72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd3041987b542daa0cd50fee820f462862ac30b4b8c70e147a0bf91861832f414060d3911c18d30a558708010b64826c41b62084905ab4d30e2d9217291541821a4786930c3840085b24147a093d0f3e859f43e720a130f8082c84124217291fa087e7410d20849068e4c50e100216c9051e85e2470860cbd0f9c879f42cfa17010f8082c847e820a131afe4e10e147a093d0501834e42d2e3b8297c1c33247912088906204ee0e17f2238306db8aa0a470708010b6487fb4143a098d0fb182b0417020bf504d882ec4139a2909055285d62550708010b6482e042e520a590fce8338c6c393883840085b24186a0a3d05898a5f4112a0a351a7e8bbf41a36171b0f8d8dd742e660ab30b5982cf4166617f30b6587a6c1316172b043587e6c15d60b7906bc8bf8418fa09590f3e859f417020c39071c82c847e8239fd05e9820cc3daa0a130fee820f46bfb17290fce8347273fb36cd1c4a827542f3a342d1f064bbf62d920b1304d187a8c3fa63775127a8d4345fc23d7c9a7ec20042d920a3d0589879d412ea0c3f11368268c3d461fd31bba893d46a1a3d7d84598396c17260d531cbecb7243fb9297d8400830d4147a0b1316d685a4c3d261f1315ce896f4718216c3068d82c6c2e361f1b0b99822cc156616b30f558262c2f960b79055a83264100a3c690f3a835d43f9925bd8400828f4767a16750f3a825d4162e1f9f051f821bc44da0b130f5185f4c475a16c9061a8202c17960ceb055a87f74172a0d9d062e8bf72767b16c9061a828f41626395d1bae87a8c2fa63bdd05bc85a2c13161733055985fcc3dd60bcb0675832f4156a1fdd047387e3c149e0acf064782e542cd20d9d17eec5ca42ed217191c3a4ef76100216c9061a828f419323be9065e87f743dd609eb06f582fac18ba1733045982acc1366168b06658272c1a16080b0f59835e4156a17291bca82e041c4209210f744dd7610020a3d068d85c6c2e660ab30f758262c197a0c9905bc4e5762d920c35051e87d0c13460d1b058d85c6c3e361733045982acc2d660cab056587aac131617cb046682de4156a1e7d072c87f3418d2095495cec20042d920c35051e82c4c5cda2ded059e8efa44c3a0d1b058d85c6c3e361733045982acc2d660b3304d58f1a415960bab04c585cac10d61f9b0be582de41af20ab504ac879f41cb2167d05c082554164216690fd48fd04187a1fdd1a4a8374c6c3b0a13068e498762d920c35051e82c4c13461ea3063e85f4c16f21fdd0f458262c11660ab3053582f2c156a166904d68397267db0afb048382f6413092ded840085b24186a0a3d05898a3344c1a0c99054c87a641102173305bc829cc11e617f3048587d2c3d16098b045982acc1036097305e585c6c156a09a30f5187b0c13a617d307118281418aa0e65069885ca413a23e6d848487ba25cdb0801051e879d412ea0d3d1e36889b6475a171a9e36c268c60da0b7905c5826cc11562a4c9836c30d4675a0ab5060287b0c103608b305958a932675b0bcb11d6c2acc2e562a4c96d6c2004147a0b1311a68bf3411260c93121682acc19661f7304c585cac1b5617ab0435837ac1b361f9b05bc835e41132372d0f3a825d45499372d8400830d4147a0b13065e85d0c12b21e7d072c859f413460b810f8d838e4164216b31fa085f2c156a1753072a8d01416e234951a16c96141a39242d861a82c4c1796171b055a82d4c13452fcd851e82c4c419a3dcd0bc78333c167a3b4c9ee6c28f477d22fe114668db342e66168b068d82de418fa09a29b66c28f416261eeb052d82e4c5a2a3ad505e5831f41566098b05bc4a336147a2fd1130648336147a0b130bcf830fc1a7a3b4d85c989834669b1733052d48d3610020a3d0589891347b1a1e7504ba85e7c187e224d05c98296c2e660d2b1526cfd043fc20dde9126c330c10ba09a3124a8ac52489b0801051e82c4c1932178f066782de42d16098b0b9982acc14b6171b16864f636147a0b131df48bf847e1a0cbd0fa18268c75aa0d1b058d85c6c2e6608b30559832ac14b61eab04c58233417260b79042e879f417993f0d858987bac1bd6173305598272c1a36095b168a8b436597209a29a86c386c3d160b1b12ba4a4361002177305a58c5d27c1b16c91bba8d8362dd2083c9306c30d42d1609cb0ff58346c16f20ab504d1830143d85380d860087b2415920cc90f7882bc43e1227f586448ee0277eb0c010f648209c144e0927056d8376c10761fbb04bd87f6c15920cc90f848322445ea0ba89d7ac5fd45e312af5860089a243d9122f584788310279eb17f31f7887fca69eb0e2105c0493d612d6176b0b9985acc2d160d1b048d895d26eeb1f6b067582bac2e660ab30b598286c13161f1b12bac35e43d461f8504914c5d6194a0aa5046085dc25ceb08010b648be5412620ae90b6887f7417021f6b0b9982cca48eb0ae90fee4e1d615c20c010f648278418820cdb04ed82b6c1bb60b7b04bd82ea415e220b496dac7e84602935b5991a82e324b6b0801056085d62536b173318dac25ac19b921b58459835ac19b92eb58400835041ab126b5865282a9411820d58995ac7b2415921fbb043d82b6c3db6167b0bbd82ea4416b0b5105b44fcd610020d7906a0879e24e6b080105c085d64486933358732825941c720e08969ac372c2f962535845985acc10361f1b0f618268a7c6b1669055a4b8d6123a3f850709498d61a561f6b0b468c8d63d9a0c3c911ac248417013c35868482122586b16a106204d0d61c120964921acb924100138358b9985fca506b0af505c04c0d619120c40901ac9b1414793fd584f082b84188137d59f24827ca4fab167104524ef5618020de10b708310247ab0c350f72820042d920c35051e82a643d32178f066785ca411aa080905324eb565a2a3f491a044cb561bb60886916ac30041c7a0dc504fc87be415720cb91ddc4c356141a0c40906ac59ec17513f5586438361c1c4a1f6493aac300417c21ee106204cd5618021fbb053d8839415b617db06068336c3ff60a4705a6827e4111a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc230ff5889ee669a0b929e3dc30d4147a1fe9040c8caec687633bb04d187a8c3d861ffd040d835e411661e8a99ddc2004147a0d1b0b8d85ccc15660b330bf98262c2e5632a1175dcd0541af20a03069c8f62c7e8132bb851e824f41b7a2b3b068d85c6c2e660ab3059985fcc1316172b195089cee682a3fdb06bc4acee2d920a3d071e82c4c2e2609a30f5182d0c18fa23a905bc8350c2ff2168b06c285ccc2fe60a1b0b9487a4c12452c3b8baa82ea268770a3d065e8dd743dd609a30b998d8ca7fb70801051e825643cfa3ec905c04af6e3d921fd10fea82ea42eaa0a749aedc5b241c7a0b1316ad82a742d3a16cf061f87dfc11260bdd1df48edcc69361ea1065f836f43f8a171905568b4242fea16bb04dd82b6c1bb608270623826f43e9a090306a64b56e10020c35051e8ee2c523608b7072785e7c16020c81069e8377c653617e90ff482064143234010b9987f143ea21fe105568b4241b66168b068d85aec3d7609bb05b08268c15b61edb06ed82de416860cdb0b3d8341c18f60c470bcc8ebd4136a0984994dcdc6c7136349b1ff982cfa693708eb129a82baa71370c3d1a02823ac13463f1b84598206c3d85371b858987c4c4c360c3d1a02833ac13460ab3052987e6c1a260b3e948dc2c4c45d61f1306498b7ac4036261b8b64830d416260d530ba98268c3e3629850b5985f2c15d6360d055a4806e16260c3d1a02833ac13460ab3052987e6c1a26177e9ef5cb7242d912deb861a82c4c3fd23a2914c285fcc3fe609a30b99822cc1aa61f6b06b58cbae19ba0bdc9175c30d4162632cb1eb5820645bf23a290bf98302c2e6609b3063587dac1ab60e5d05c985f4c17b93d6b8b64830d4147a0b131cd585ccc2d1609cb063587dac3fd60d1b061e820f413461ea3072e87b0c2fa61669049e831f417260ab50f3c8396c3f0a08b3070d8248a57571fc50b8c87d44155a2d0905968ab143d7539ab8b64830d416260a73047985fcc1216088b072587d2c3dd60a5b05c98f4ac5416083d047582bac2dd608b30b59826cc14d61f1b0fe5839743d461669128c4f4ae100216c9061a828f416260c3d1a02823ac19d616eb1df48e4cc13461ea3045982acc136617d304e987f4c1c460c2305a582b2c2f66098b0fe5832f4156a0c7d0fde890d43cf20b6104e887ce412822ecb04e487e54184a33349765c5b242e5209550f74821942d4932cb8b64830d416261f15044a834dc109e1f5f0be48317c2fea354b055a8372c3f9608b304d9829ac2dd60e5d061e4d52e1c7a17e90fe287d443fc20aad168485aec3d7609bb056d87b6c1bb60cdb0b3d8341c18f60c47178c87d341a9a09b50481884246f170bc30fbe82612771721f31db98a22c12be25729ec5c2b0417012d8b96da820026b170a3d04c5828ac2e5634731a0a4862e147a0c6b0535879ac2e6608b30b5982ccc3d160b1b060d8d05413460c7d0f614a22e2d920b13061e820f47a1617c906498b4541cba0dcb0459829aa7a1716c9061a82c4c60161733052d8a82c3e260d530ba98fce4134616e911784a82e2d920c35058982e4c6b3217d30419859a445e21ea29805c28f453660b129ff9c2c4c67e61733068d8cdcc1aa609a299f9c296c47e716c90589830f4107a38b305c98f2cc7e7131f39aa4890b243e70801051e82c4c3cea09750bcf834f42d1a0d2b059585cac2e6608b3055985fcc10360ceb0b8d8e8a4134632c5061e4edce77d2096113994cdce147a1feb068d82e6c730a09a292b9c28f474522df90bf98202c2e660ab30b45820ac1a560d1b0659837ac682a09a31a39c31f4197a1ffd0bfe8fcd417ea168c9fd9c2c4c18be0dbf19508b7e42fe60c0b0b99826cc1a360b9b06ad8f064134529b38b4587fac1a3609a30f518354c3d8617d3063e82e4c53b234149e59c5ba41ca6242d1aa48344a71670b130be98374c3d4628c904894bcce3f06178306df49cce10021f6b1df485ccc4a6523339619859ea7a67380d12ec835326a670dd91524494ce3f423c489c99c7dac44663be89899c33bc138a0a6e9f19c39742e660c6a9b19c7fac3d85263384f08a4c274670ceb061e4a8ce2e66168b06bc488ce2e660b3310cc4b0ce15b609069a19c28f418fa174305bc8db34406717330b454ff4e100216c9051e8326416f2168b04c585ccc1566096b06758e5f24ba70801051e82c4c1aa62ad3064c82f3c16f20b9319a685a2a55a70b131c69835e42d161733052d835fc172538d3851e87ff43f0a375305bc8b54c2d153753851e831f41afe2b53851e8f8a41625235387248df5410792d538b998286c124525538400828f416260d1b058d85c6c3e361733045982acc2d660b33047985fcc1116178b072585b2c3dd61e9b052d85dcc1c16170b05a5830ac3d560a9b04f98262c2e56086b0fcd82bac16f20d7917f0832647f862ea312898ab0c66c6349305d185e8c142617fe9a49c20042d920a3d058982e4c7e720a5d0bce85ba411d2083d12f18212411823d138fb882e041cb233a89289c5b24147a0b130bc48858c1afe35e30f588259c11ae1f37043b859dc3f920b931b0a8dd7418b20c7d0b3e8275c712a0d9d042e87adc2e321f510fe28d18c156e0a1d06bb4d78e66c625e38400830d4147a0b1305c98f1a47e720a5d072985e741aa60ad5046a82894521a3f63049e879f43e720b2104c68e7f27ec70a3d065e896d414060c0304c68d87266c708010b6487f742dd2172912ca82e04118217410f344858e2d92083d061e85ba46c2a0d7f051e8fce46eba167d0689835da68c70e3d0b9182ab42fea1fe1044e85ac42d761ebb04dd82b6c3db60ddb066d8209c2e8e0c47059382cb44b8a0d4d05e18240c14852ea3840085b24147a0b1305408384416220c57070085c041792082905c98d854197a0c59063e879f41cb2167d0f7387f34712a17e70fe28325c2f3a1f510fb88c08c1ace171904f88345454460d1304ab4a88e2fda2c230f8b8287412ad2c23855687f84159216b1154a831ea604708490632834227f870c35058982a4c3e26) (ReplayFast.packedGroup 6 0xa3d05898268c3d462105066188c7c184617fd05c98cd344c69231f851e82c4c197a2b530f7585f4c43f1291f840085b241a36089b0b99826cc166617f306b98d3ba643f0c7918774887e2fa61fdc9e0fc7d0c198623c89a0fc90d41701241f94ca8268a703f16c9061a828f416263cef0fa18330c197a0b93061187a8c1636171b0f8d822cc156616b30f55821ac15d617cd062e8a82c2e52083d0f6a830cc13c60d1c9e77c268c492a1fcc9a77c34c412622f9506c88ed2261df0acd0b8e8b5bc2f06177e9bb7c5ca42ea616e9055a4adbe147a0ddf19508f5be6f320cbc96b7cd76c2cfe3fb70bfa8eddc555e08b707278e43a5cdf17550578886ba4cdf0b1305c987b0c14b617330ff54f1be186a0b1304d18346c3e3617330b598296c2f9623af0f8983354156a29f70fca8d662475f0c35058982e4c10aa0d63055a8e25411aa3f3890d7c357416d13eaf861a821541ac60a1315e887a92555f0c01071e8f8bc2fd23a290bf985ccc2d161f6b068d8268c16862a4f0f508f4bc721e099905cc87f145c9d3d2f860087b242f621fb106388f73c3f8a1f5116114f8be18021ec9106785ec43f620c710ff08f73c1192087b053d87b6c2fb60cc7052385c9c19da0aad1be7c38f42e460d4d0fa68240c16fa0a429ee7c38f42f6a1fb504da834542e92087b053d87b6c2fb60d07066387a9c148e1f6d0676825742dc60b7d057e82f0c3e9a0a2d04c24833e689e17330b4587dac1a3609a305a18a93c3d42254f1c874b53e466609849aa7ca1447f29254f8600838f413320b990fe285c645c9f1f511b27cb4242d0a2eb90f5d4a93e147a2fc705bc8971c18fa343a9a27c30041c7a17f3052d8e43c13320d9905cc8373c2d921ec9061a82c4c3f8a17190fa887f845a1223f70b5d87aec137632710f6982b6c3db60ddb0bb4820d4172617070683831ec2e520e550b4283214168609b504d1833243e36170904f485acc171e0d450be585a3c3eaa0ab49c87c7f84621d290f92168abda621f0e3d0b9187f142e321f5105568b4242d761ebb04dd82b6c3db60ddb066d859ec1a0e0c7b062382c9c5e320d4d0fa6826d41206378b052148fde2e261fc516848a3dc2d7617c313bb4a7de2d920c350f8d8ee142d6617cb057589cdc15692af78b64830d41796166b067582ad43fba1669072e4a3de2e261fc516848aeac2d76095d13bbc2b6c5c293b778b64828f416261f15064a834dc109e179f0faf85f241926354b168a8272c1b962d350b99822cc3dd63ad50fde87f142e321f51148687fbc13e20d1516114fede6ace3c570fef88cdc13461ea3045f8287412c2273316c582ccc3e660cb30b99822cc156609cb06b58202c12b61edf195bc2c4c74523e9705898e2dc172524b7840585ca2716f16c9061a82c4c3fa617d3055a8de144e6f16690fee4ecde2e661eeb052d88f22466f080106008346c1636171b0b99822cc15660b33072587bac14b60b4b0bf58262c10d61f9b16c58317c1a9e16b70fe285c643ea23a571b6b85e641a820b810be08fb5c18821ef1048682f0418760a3b056d87b6c2cf61ebb16424fb5e19b6214504ed4db5e10020a3d0f3c890d41702094105a089d5c64ae0cbd049c82894193e3a15070a8bd5e183e09f1056449d5e147a0b1305c98955c7cae0cbd1c06824e442ad2557868e8284c701a0de310abc3854193d3e57868e85d8c701a0d15060f4e95e3f762445063d4c95e2e8634b904be4f15e10020a3d058989a5c3cea09750bcf834f41bbe3f41069582cac2e561733045982acc2fe6096b040d833ac2e363a2904d187b0c7d2f1f1306a98f81c48592697851e82c4c77d22c1704d187a8c462e093d17e387ff42e660d790bf9825ac3d1608b3040d87b0c19263a291dd348c5e186a0a3d12e38d0ec18fa0b790b4587a2c2e6608b30bf9829ac494e1fe9040c8e8a465420a1d0f6f4b05e186a0d1b0b8d87c6c2e660ab30b5982ccc2fe6098b0b9585f2c16f20d7914f387fa4103232a119dd8ea9c6eb929e7968a8fb9c5b4e08be9f73c2004147a16fd0501834e412720a3905c08296415823f4118998353c193e0c1f0b8c87d441c2a09f1056487eec10f60adb0f6d8209c1a0e2e069ab3c2004147a1ea11b338949c109e0e4f11338353a6ccf0801051e834dc116e16b71133cefa45b4e093d19e38bf1c2e660b3304b58ee9c2e360ab304c585cac5d753ba7851e82c4c13461ea316138f9ea5b4f0a3d12e38d0ec43163aa704d18929c18fa3a2905bc880cc2fe53aa7868d85c6c2e660ab305998262c2e56273a9253c5b24186a0a3d05898268c3d460c7d1a1982de42fa61fd304c587f7415660e5d05e58f8d24a4f0801051e8f09c3cea09750bcf85cf41bbe3f41069585ccc2fe63a291c414f09e77d221c69613c354c18461ffd0fee835e413160ab31ef5890b25f8f0a3d0b458346c778f0d790ffe87a8a678f0a3d1d148b7e42fe61ffd15194971e186a0b130f898324c568d21c78600830d416261fc50fa882b8413c20c41066d8276c3fb60adb06ed820ec15f6090705038249c5bf61f1306498e21c568f278704d18346c1636171b0b99822cc15660b330bf98222c1c9616cb04d587bac3d360a5b0bb98382c2e160bab04c585cac10d61f9b1d1482de41af2372d051a8d78a4f0f0c35051e82c4c2e860b5306a9832f43dd609eb06f582fac2e6608b30559826cc1416168b04e587b2c10161eb305bc835e47452248799b182ad2710f0c35051e82c4c2dfa2e0704d187a8c16a60d530ffe835e42d16098b0b9982acc2fe6096b05e58e8a4156a3e079ef587f725c0f0801051e838f41a36171b0b9982acc1666098b0b9582de41af217990501834e417020a5905608fd04183e16bf06aa826f41786098496fdc2004147a3c7b11bd8346c1636171b0b99822cc15660b33054d8262c2e561f9b05bc835e456f6343b05018300c1a720b81052c82b0419c63f410509836fa56f70a3d049e8e20a46f70a3d05898268c3d463e7b049e8d0cc3d261fd315ce4f9ee16262d351a1d87b0c5a2a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b064d82d6c560a08e2b708c7d4c712a0b5b0b5185ccc8c23096b37305e846155a17f50fa887d347c4226990fc3588464db20ac311e28360c3dd61733064d82d6c78296411861a82c4c123a0c1514c2830f4a2c20a5d171458046186a0a3d0589822f4174617a30bff826bc123a0c15070982e6c3f360c5b0b9982acc13660b33067582fcc7f3238b8a6f0c30041c7a08251d24917863df21eb90b5c8eee2d3c30bc506a25278616260b93052d8256c2e660ab3068d837ac7e922fc704d18d0cc56a546e196e28eda2f5c33f992d70c2ccc3e660cb30f5985ccc11660ab304d98272c3ed60d1b06b58202c12b60beb1fa49d582b1c309c310225a3862e560b8ca470c7b242cf608fb05f482ea281c31ec90b3d8361c17520bd506725dd86147a16a30f7e8268a8ec329b5068d5ed861bf60bfb056d87b6c190e1e8704929b50286c3080105c085d6412421678a6b0c23342f99756184d187a8c656e6e61062e87f72b2c30b13061e820f414ba3e18a8b0c247464224c811b1f5f9862cd225191f9c5b986162617d3066e5d9862d920c3505899cc8412917a618ff0969867b7208f6b530c20042d920c350589828d42ea60b93072e823748f421f69343082122c8c356c132d087e0c117d58618656824c2d0c360610b92825c469ea1678b030c20043ee209550500823042d862d6504e885e142d4547a18400830d416260ab50f7485d4c3fe2080905c982e042fc637950619859e472521f38b2d0de684b38145a186a98d662f34349a10f5f82e0c2ffd49a1b0d087c5c17060956b0d0d7a848343094f3f50c2e0c185d5ea18b64830d416267e21062f8377c197e0ab721909f4843e5a0dbf1908830543dd609eb06f582fac2e6608b30559826cc2de609cb063587dac1ad6080b0f59825241c923f5f3d908272419d208e92b90c5f74156a1753072e5ec862d920c3505898ca84e64308690fd493b042fb94321848e836fafa4316c9061a836fc64220c150f75837acb7021733055985bcc3ed6080b1c5c8392419d232a0bf10c22b41706098305418387483820d770f6f82cfcb44320350f75827ac1bd65b810b99822cc15660b730b79820ac1a561f6b0679824ac1016095b061e99704100216c9061a9af0413920c5d04348e2e418921ee50684828041a420bf50f465af06100216c9061a85ca419d20e49062482f943ee20a01066085c343d1965c18b6482c4c76d23f18ace0dc704115e0b8305d75c7067b720b830bf085c3a83830c3f065f8bf8466922034a760c2ad410660cdcab60c30d43fd20819060c92d04fe8262c1068785f84135d62c18b64953041a5e16af057385b5c5f325b40aa60de304b18217e105ab5e3062fc20d66ac60dbd041bd60ab3040585f8413ee0a0f1d145fd063e1e17e10bbb5bd0610025b411edc880d416020c8116f082fdab68308af0b97880d296830d830b4187e0c3d7e1f1704a782adc56dd6d4186aa87d641b49754187248e2e419d21728a2a0c30d42d8a26d9181f5a50617e60d1304d98316aa2833fd5060058506162a0baea0a0c30043d921711044885b9c3fce09e70be287d641aaa3124ad20c332415921f0906448abd2a4830c010f6483324159216f106788da6298833db90ff0822baa8830b1304e9827441cca3e6cac20c30043d920e3d05ba85dd42e2e0cb705ef85f7c3e5e0b4d041282ab47c421f870ba88aa22b7031eeb06f585ccc15661f6b04058c41287030a3d0f7e8aae2bb030801051e832642d320d0116e8596063de20af11f1c5e606100216c9051e826041b0209b106d8832f4149229f90f755ba064d0a0b68a740c7eec14f60adb0bed8336c3ff636e8ad40c398c19796a8191628b422950316bb04dd82b6c1bb60cdb041385fec45a96c8184ad8957a99030a3d05898268c3d460d530ba18294c187a0cbd067582ff4156623fea040d54048e020d1b0f8d8d0142e6616b3062e8a97a8e030b1304d187a8c3e86231f061182e4c14b6095b0b9982acc19360b9b06f58cc42aa030b130f898330c7a0a09a2ac80c5b24147a0b130b8d87c6c680a2985055985acc1ca61f9b05758304c107a1fe305748288c18060a44a500c5b2416260c6b0fb58346c187a083d04d187a8c1aa617d3072e82e4c139221b5072d5a0062e3a1ff6a400c28f416261eeb052d8957c5f920b9306758d26c13a60ab30fde88ffe3f360c129effc36fc3e3a170e9affc30d4182a39ff858e836fa53ff0d1b0f8d85ccc2d660aeb18ec4dbfe187a34050fb5823ac19d609a30f5185ccc11660ab304d587bac14b60c2b05d585cac3d5a0801051e82c4c42223c7f065e8308c17260cc3052985eb410da0cc104fa4f9fe2e660d2b068d83634171a1ea30bfe85bd4463d3c7f851e821f43f7a17ac923fc20042d920b1310df87c4c1aa60a5d04d182c6c2e362985045982acc19d2177304f985cac18920b8d066087dc2437f08010b64882fc1a36171b0b9982acc11e6359904f985cac1392086906c6831241a420d08905fc5b2416261ea31c4f85f4c17260a5b072d85ccc11660c6b06b58397413920cdc949fc2e3410fa09a2909fc7d442e322c22971fc296c5415363f851e8cfcc2e660d1b05cd8268c3d460d13048987ef417fa231e941fc5ff41b19303f9df4820f467e6249f1c5985ccc5f8e3d8c95efc30d416260a5b167c85b54172535df8fac826924bbf17330bf985ca253bf0a3d05898a47c10ba09a30f5187d0c1b9a0d311d9b879ca45bf16c906c88b9d42e5134df8b6482c4c14d20dcd1e4f4c37e16261f13130d4fd7e2d923819170c4dd7e3ed60ceb057585ccc156616b30f7585cac3e36291092afc2c4c187a2119041e4c57e1a361f1b1a0285ccc2d66179d0fce8a97e15d636d8992fc2334703d225f840085b245ad22b9f17e48296c12b60d5b0b9982acc13661e7306598302c74d12b9f840085b241a36089b0b99826cc166617f31eb44a67e147a0b1304d187a8c184617fd05c9836341aa6172b1f24830f2793f0d53072e4b27e15662af69a4fc31847971249f9ff9830f2713f) (ReplayFast.packedGroup 6 0xb810bf985e2c19563c69058d85d04158208c104598382c3d56081b2d148354c2cd231c2ad14c30d43cd20e5526b087b0aa4530bcb05b585c6c12b61ea304d19dd24c852173327e4590a6147a0b130b458bf1c16f20c7d2fe487c4c3fa617d31dee8f9eabf930b1313c382e4a9f9357c9373087f72af9316c9061a9f98416257bc98400828f43e320c99054c85a643d3208e7066b87e3c149e0ccf05678340411020b3d04bc85a2c3d16098b0b99822cc15660a73047985fcc12161f4b052d831cc10960a6b040d825cc17960ceb0b8d87a8c13464cc906175f3262d9235990b74890b2999316c9061a82c4c102a091d040e828742eee094f35a482724b69277490f6187c4c14ba3fd312165dd26186a0b130561831544a320b92ada4c317497e16b498b6482c4c2e5245492aa482d3c1986244d1acc87f4c1c465440aaa4c2b342fea4948a2a4c5b241a6258611a6f891d292930c3506188e43c18a20c8f070282b0c146a3599157b5d92610020a3d2924832641532178f0667825e499126788a924c30d416265f892a249712619261e930f6f82054cb115449861a95e24889308150bbf5e12611a22e6eac24c7dac1a365d88a424c5fcc1016173305598346c1bd67d88afc4c30d45fc21eff040a8efa2af1347093b4459e261626168b04c585ccc15660ceb0b8d830f4107a45a104d15f6269b125d89861e96a2410794d898fb58cd348d1155899fca95022cb130a3d168a8272c179617cb0b9982acc2d661eeb1b668262c3e363bc7065e53a2683622110bb44cefa4187a7289041e51a26147a48892e4456a26162609a306a9882fae5130b13186f92784c6123598be44c7e746dfd5c8994cf832f2d913227b0fb5532262d16098b0b9982acc14b60ceb0b8d965843d454889851e833ac15d60ab30b5985cac3e36293eb784c28f4463e0cbd0f518fc243dd5470985898efa4187a083d052e8b8fc93c263098b9985f4c62217d09861a828d44aa61ea312e98268aaa13080104f98262c12920e4905bc835e411822234a884c5b242de61f6b1f745f82618626a08af04c7b242f520c5d05d487f743e1217d50fe887d7417d16a098bd4935c294133bf513885c826186a17e513e85882618023209071e5f02618420b80ae04c2004d8130a210b865302610020b4105fa550265f060c00b204cd27c100144098fb5833ac2e660ab3059985fcc13e63f5eb004c5c341b1940098b6485ba411d22352b7f8cabc410014ff1840083924171a0d21141a51fc661920ab4bdf8c35fcd7e15bf185569d7c2d7e31f4f3b7852fc62d16098b0b9982acc12d60ceb0b8d87f749be36e610f515d7c618020825040889c44104e0a27049382b6c1bb6083b0b5d825ec3fb629a93778c5ac46c424370bb78d75c42efd56f18b5d8faa415b60947066656bc67ef2241eb578c32ac11994af1860087f142d620ab104a89f3c617a20c40ae78c7b241c7a17130b4a83654189e085f046f85b7c3f5e0e5f04de87f143ea20827056d8241c190a1e850bcc82d0c6b9167718556835343f0e0c47056d8376c2cf609bb144258dc664420c40a1b8c354418817d718bfa831fabae30c35060a9dec29ae36471057282004147a177f048e985c419320a9905e79b144ece16171851e82c4cef620ba30bd182a4ce0e176718400830d4147a0c990f4c8340411021f0f048a87a3c2ce21f95045282d2c11660bb30f79823aca2a16471861a986c43dca0d7f2fd85a1c619b208d91e045c1c6123a0e13171a8a6d417357fb18bc1879e2bf631f4f3bd885dfa9f63247905d75dec61626091d21d887dacd7a217331f9c8a6143dd60a5b1c3c9fe4287630b13048e9cac4c8216db1bfa882ab43f0e0c47056d8376c2cf609bb14d485ac41aa22658a8d8dfd44177d61b1b7589fac2836328f137305fac61abe1e7f29585bac6186a17ed1cff83054163a0b130f5f8253c8ba27b513958c7c4c806152b185899a74415261f133f1885dfad963255314fb532c6100216c9061a82c4c106617d3299885ccc2de60b0b0b458272c1a360ab50f5187ea43f2a0c551fa48360c109209eb21b0822cc14020cf3068454cc6100216c9061a823cc3dd63f490f5185c6c3e360ab30b59827cc131617cb06bc82ad43f520849049083422fc630801061a828f4123a0c15201887c6419320a9904738335c149e09cf0be78340411020d8f04a79e0c42f061e791c598262c7c92083cbc18c7c3cc2a20811061e97d4418ba7f5105a7500c62d920c3505899af44107a0c3d1b1f820cc2cd23211106482ad2d7a30b130fb5833ac15d61733055985acc3dd61f9b0f8d8c844122609d30f51517462f0646e13d7091502d3a341d133688368c2f9e6ed10fff50746139e0dff05ff9bb46123a7b5114c2831e4b0a166d1861a828f416264651063c90344174617a3052b879dc3f9e0d3f0f5f85ffc1b3e0811048e83054bea20e133fa887e6c10fe0ab3062e8e8ca81a37b510bbf5fd46155a3138afa8c7e1c1c8e0adb041d8336c104e080726f05ed46186a0b13048e83054530a7551320887dac2e661eeb052d8c844ff21755184008340411026151061e8fce42e660db30b79945462ec238b8b0a8c7dac19d617330559823cc2f6609f3068485d841c9146518400828f4c02252912fc882474530a5851064c82a643e1e6c518bc1879e42d16098b0b9982acc19d633f2ac28c2c4cc8221f6b0b9987bac14b623c53fc8d320417255f918f64838f42e260c2f051785cfc16ee0d5706df82e7c175e46e12d708fe6477d249e12e488314c14ba3bd50b7087f742db609db0fae87b6c1bb60cfb04fd82e1c3d8e097b0bd382ea45352085305ea8262417d20813067282fb43fa21f030bdc54a46186a0c150ff282ebaf92320330f3c57246186a0b133208836fc175e1fe52d708fe6493c20a5d072a87f74ea22167118da85ccc10e60a0b06a5879a496220a5305618330c3d4a0a59052852c46186a09cb068d82ad4134623c504f5822cc1ad63deaba88d88443ede1fc53d08829fc19866e11066e825ac2e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1306a98394c186a0a3d19ca8279410061fe2af42c2c4c9902480105c987d0c18466f08a342c7dac15d617330b5987c6c3d46480104d158a16147a375f041e8f9fc6b316c8585898d8fc72b2337335e8889ea890b75410b645e21618f258858b64830d4162676490bf697c141652178f2e2457c16f7925f892a34879fc186a08cf222496412f60b0d89062056c163f76087b056d87b6c190e1e87190a50c1616861e84be82cee145a523784b682c28f44f320b12ba82c5fd4621d5505871e85c4c1c860d43132456416100216c9051e82c4c77d262e9253485ca42ed21e6f2cfc93fe4e3f240050f899d5e43fba16e9121682acc19661f7304c585cac1b5617ab0435837ac1b361f9b05bc835e46e5a0a03069c82e0415823f41045f5001693c208dd0fee826b4b9f14ff9861a828f416265bf91ec687c4cd1715bf98400828f4127a2fc70b9982ccc195608cd287c830d413ba757924f087b54f6f279f9861187a8ab3f3083f24bc5a7e63f8a1fe133b85c7e6100216c9051e83074b9f21fdd046e833a42dd249e139b4955a4485a0b7906bc82124156608c1065987dcc1bd63d12ae7cc30d4147a09dd3abc92784770a1ed50f518268ce6d23e7b063e82de2a1f31fdd1acc9f32419860ab3120f8262c16f20d790ba0834e417017b79851e8346c2e36375d0b9982acc18461f5b04c5830cc18060d78a6bcc2b6c67d97579861a82c4c3e260d530ba99f42445e209a2a4bcc7f14d9320acd06af971e282f30dd905e05f9e62e660ab33e645b9e63d92427905d4828342cf60adb202c5e9e61c7a171304a18350c41717279867687db419a6175ca13cc300477021ec8ae3cc2edce8f20b7f3c3c5d1e62efe091d0607591e61aae091d05b35e1e62f1217190ff087a5c3d920c35051e838f4d1b2177f04bf9a3a415de7f390726992e42dfa093d17e3884242e660d7d0fbe82ccc8d720ba90b3d82b6c3f76380d068a838541c3e20150b4f8262c1b1608d5049c82f8c7f620ab30b5982f2c10b60ab505928284a8d730c0105a885d54ebd209850f988241c160e17d1056d8376c19b6167b071d8b044188164b9861a828f44b8e3d8d345cc7b5411ba395d065e8ef7463921eeabf9cc30043d920e3d341c82b6c19b60d3b0b3d8209c17520b510baa82bc4ba720c0d050685e34a9b15d398600838f48c720b4d04238311c3db60ddb051d85dec13760b691512836742fa21fdd06208237417823d8d06ec85bf4137946398600838f4111a1f0d0620826f41bb20bc1134a838ec1276380d06ed85f6c1a2a1f7b058382b1c134e55d8b41cc30043d920e3d061d87eec16f609070fc38231c114e16a71c06826d41a2a41d905a6822343e1a55d905d4825ec1bb609db051383104137a09511a99557661c7a0b51057885d2416d216ed05ae833b42dc60afd1d92507663d9217130b9183034141a178d396c82ea416a20af12d6cccfb416d20ad30fe15cb6618020e3d0f3d825ec3db60ddb059d8276c144e54d98620826f4191217d106dc85a82d1b30c010f6497964bab20c0d050694d648eb20adb0fc399a642e9a0af123cc51d663d920cdb0b3d82ea416a20af1380c54d661c7a1723352c85af414855d598f64838f42e264059056d859ec17520b510b588f8843d766a590f6d8390c1a860d071324579663d920d27059382b6c1bb6167b04dd82ea416a216b0b52cc7b24f7324059056d859ec17520b51057885ac43d7609bb0f6d8376c198e0c7b062382c9c2e920d4d1be785bb419d94059860087b242d761f870b588353416a2095123ccc223477017b998f64838f4181a0a0d0fc6884242dfa0e0312e3927843da66199056d87eeccd32380d0578879b41a920ba906f68b1e43cf56199860087b7419b616c70be383104191216dd05f659a6618021ec90b5d87eec2d62174905a889fd2a5330c01066d85b1c18820c8906f65b2663d9250990f54826a412ee09b7384c82ddc123a2d6f0bab5c266103a0b76a84cc2dfcbe316099848e82c3cfae2390eaf8cc25fc18021ec9071e9f8642e221f110448836a4152e0aad06ab8247416ce17190ff085fd447ee0cb11f1087b4c2d761ebb24f082b6c3db625c704138341c2dfa234504de5f8663d9217133c0c836541cbe1f51055685fd494320df7048e8277a943317190ff08b4247c421ebb04dd87b6c1bb60d07062388d141a9a1f0d2e785e066afd2178904d68c87c177d7019860085ac47c4209bb05068376c18820c7b064485d22afd371e9071e9eba43ea27a110bfa99dc4120621090fbe82f0cebd22d0905da8b53c535175e98f6485aec3d760adb0f6d859ec1a0e243105d45c7a63d923bd5066d8276c15b60ddb05a3825ec1a8e0ba91d429aba4f5d30a7f048e8203ad5d317f5055683574199a092cb174c2c4c90d23c6905bc85ccc18b20d1b17e387a8c134638c10561975a2d1d30c35056a95da493c2395d071187a8c1a36375d0b99828e457bd5769858987c4c485a3d8d0559828e413160d78b9b4c5a2c1316173305599f324521d5d6995a987f4c51994d69848682f02ead3173315ef555a6186a16f30f79827cc1be61733045982acc2d660b330f7585c2c15960bcb0b8d890b41b160ab50f5182de46f2a33e51cb0529a62fe60c0b0b99826cc1a360d5b0f51990a413454c698fe282d44190954698b64830d4139244492dd4561a63f5650690435521a62d16098b2834c5ccc15661eeb052d85c6c5f916fa9851e87b0c197a37d10ff559ea62ede7d7118875eea62fea390eadd4cefa4135a0c350589948a415660cb30579827cc3e160a8b04c585d2c1456172b0435837ac2d361f9b05bc835e4965209a3068d82c6c3e361733045985acc2fe616cb052d8f1a41c1617cb339487f74b9521f13072a8921ab9530c35051e82c4c17260dd3041982ad43f2a70a90509859f419c570a9a0548ea9cf7e20d1ca054c28f4197a25b50501824e4131a4cb1068e59ca62d9209dd0b348297418ba6cb0a594c20042d920a3d0589831f4197a0c0317e387ff414720d39049c85ccc3d46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bb58bf69eb12e76b0c35048e830546c7d43b59fcc96212fb6b55b5072e820f414d608b30475556d67c663598b2dac7f043da145b58b64828f4162609c92d5a85ccc3ed60d1b041e8aca415d208dd05c98ad4c1cb60dfd04598292c14895ab5851e82c4c3dd60a5b0fad8d664197a0b93041e90e045bd14cb5aa5a82c4ae96b17331f38552d62fe60c0b0b99826cc1a360d5b379a522d616261f6b057585ccc2d660a5b0f8d9bcd6ac6a0b92a79ac300419b60d3b161a59cd618ce16d304295ecd6ba6a4ee4ad9ace1e464221eeb2dc085ccc13965934a19ac5b2411ba55d4ae9ac80d477126ff0a69ac5b2464220c830f4193694f24a5b80ac9ac5b24186a0b13052e8ddbaa26b0c35057282854122a0d8f0f4788f543f2a27d4ab1ac30d4198a0e230f515e8d6186a0b130f898274c3d460ca3056287b0a846b16c9051e82c4c16661f33065985ccc11660ab3069587dac3fd60d1b04958202c12b60c3d041e8328c1aa60b93046e85ca418ba1ec3049e821f4b812168ca5eac2004147a1e7504ba85a3287ab0c3532ea830542efd6dd5842e89fe29bab16c904e49f822abab7e090b9459756d8ca7d952baa87f7c3e9e41d4a4eac30042e9a1f4d04468c35283ab177f051e93b5416256ed58b6185a8a9dab6cd50fb585ccc3dd60a5b19089a55419460d130fde8294cc5ab0cbd04f182e4af9ab49553eaa96e02d9ab16c9061e820f489aa09c920aa51356162640d5224285bcc2e661eeb1f9c8374cd2a940d585898202c79ea0ab306e9837acd2a9575585cd8e0d4bec94755858987dac19d6173305598296c3f360b9306e98244afaab0c350b629255477d21eeb06f585ccc156616f3040591212d2ab3211048952556186a0c790b628fd24b10941558b64830d4162640092884833a42e660e490f758d66413e60ab305e5833ac187a085d0ba98354c156a0ca3046282b142d8a088319088e7fc176e09ff0f4b8357c18020e3d3dca94e5416ea17750f978d1e417be17df33b8831baf72b088f139282a3c1a9e7a110ba754e569f620a7f36d8836fafb2b0801284a85fcc3fe6080b0b99822cc156616f30415834ac3ed6510906798232c12560cb304a483924802a0c3d041e9ca549dca0b8d06c6833041a420b80b94ac2004147a0b13054c87a641a020881059e87cf42e1a1e8d05d682fd47372083306e9839941a1150958400828f416265f65247290054882a0d01044082cf43e7a6c15208a830bc17060d13048982e3419460dd33a8a8294cd9124484ba8ac5bcc3de609f30b99822cc15660c2b0675830f463b20c5d05fa504562d9217292884833a42e660e4907158d6643de609f30b86822cc15661e8d0615833ac187a31d9042e82fd2d82b083d0fb585ccc1c567ea1300451056147a4fe52772820f4171a0d8d0651821f49bc940158400828f43cea09750f4653f96186a0a3d058993b94171a0d8d0f518328c158a087d26f2830f4890a1ecd06a98fc6c3de54de5840087dac11d60ceb220485ccc11660ab30599830ac13e6094927f88330417e95ee58fe8881c2ddcb56e52772c260c15065a20ab72c28f416260b8d06c685ff4b9ca17d304918286c2e6616f30fb591212b9cb0801051e820f4b70223530fb5832f41a4217330f7a8f12291cb172b0f9582acc2d660ceb06f992192becb1f9b062d82acc13660ceb05f9921928ecb0c0125408e314632a0dfb05fd85fec15b61edb06ed8336c1476177b0fa394594188217d1065c87cc4544a2ab10f828e942a2cb08d913195859610020e4105a087f32bccb097b1c628376c144e2710ab32cb62cf8c96665a7409bb14f38a0dfb15089490294cb0dfb04ed8289c4e2222d4a132c309414c97c65845687e0cf1096c65868d85c6c3e361733055985acc2fe609f3057592196890a083cb832dbfc489095065872e85f72c0cb1ef93104827e2ff4b17f3040585ccc156616f306598fe64129147a586008b154bd4a2308b5d2c28f4187e2fe119a4832f2c74b0c35058987c4c106647f11acc53696147a0b13065e87bac1bd61733055987dac12b60c3d052e900c4172541a586b182e4afd4b0869061e57a9615120a7b0bed87fec3df209f90b5c87ae4d44a0c40b552c2cfc17060ddeb952c30043d9217130b9187b74458a79c5110a8a6a41bf60bfb0bfd82b6c3db60ddb066d8321c1b0e3f55068385e1c14ce0e250bb297f143e6217210fe883104175208d90baa8261414ea0a330469834cafa4b17191ce8827e4155d4d25935a82002ea4b16c9042e8317456a67925846e85ca2b24b0bfd065e5a4962e660ab30599944967f325508b092c30d418325e24bf12c394417815e25848e9f092dc4b2711135889d52ec4b0c4313888210c104e7a25907882b6c61216a258600838f43db209c104de8b14416917c25ade294f12b84b0e3d0b8985c8c137a40250600838f412a20b512fe28310481c217d105818e0c2804b0985046987f0abf8b0c010f648254416a20c410b4482ea28f8b08d904a88e522b78b0c35060a8c84441922d14a9e2c30d4147a0c15168a8a024179617cb055985acc3f361f1b10a85e71618020e3d0b3d825ec15b60ddb06fd8276c144e45e104fc5bb161c7a09f90f7c8dba42db21eb91b585eb162e3a6845061a93914868a4081250085ccc3dd61e9b052d9c314898a0c15058e9a002898b0b13364287c4c9902261b1a025c316186a0a3d05899f6241636171b0f8d8d01411660ab30b5982a6c2e561f9b057582e341b1a083d36c28cfca868b0b1d06df96124909217330f759f6242e361f1b1a0282acc2d6609f30575820f42e1e0c35224287b9417ca247ea722df2246dfe179d314282e74888a3dff14ff8ea643d4642451aff91022848b31d912af85ccc1ab616f304d98302c6bfe3f5ea222c30d4d90a0c1506075a1161626089317f087dac11d60ceb057585ccc11660ab30b5987bac15361f9b0f8d87a8c135a0b1d065f87bfc91123310a1c2c30541a257d85844e836fabb0b1f1d34005b6162fca798505c98374c18260a7d06715e6161626) (ReplayFast.packedGroup 6 0xba90bb482f449e6a48e10fec87d743fba0c5d2bcec5ca42fe6173306d985a2c7e6a0b60a5cec20043d920a41050687bc42e921f0905d485ea41ca20bc105b485e641b3a614d0fee82e04486a168b04c59f9e497e17e9d8bda87f14176e08010600830d4f51a0aaf0bbf879bcf10a081524348d0e4718216c3068d82c6c701a1733045987eec10f60cab0f5582b6c3db608cd066d828ecc2ca49d505c085cc42f822435062085e64141a2a48a38ec31e47b720d5f046787a5c16fe721ca98edc4747f2a3bf51c0687eec10f60a7b056d87b6c2fb60cdb0b7d87fec148e7ded330e5c4762cf6097b1c6282b6c1bb60afb06fd87e1c13b60a27330ec27e43df20b4d310483034141a17d8b90ec20942efe4081360e85fdc162a35e4b60ec303c162a171905db830d473a27d250f7c91e94701a3bf50b4f87eec66aa09e5056d82bbc19b61f553ef6988243cde0e1f1c6085e5445e14bedb1769cfb6123a177ea9f6c7b242d624af11f7c5f7b618020e3d0f7c9a1c413f175ed859987ccc19661733045982acc13960d1b06b58202c12b609a3195b87a8abddb0b33065987acc2e660ab304d98346c12b60beb3576c268ca69a1ea2b976c272c4bd217cab176dd3b49a9a550139da85dfad9db48ed0fa7993b2e9db4b4d0bbf553b6b1da0aaeb276c5dfc969a0c0ebc76dbfc41b1958ed8408822fad1db4385061a523b62f121f4f2876c5c749ed960ed86008336c2e0e0c41065c87d129edb0c010f64931b4975a1711044883244152e09e72e36975b43d4278850bf085b9abadb0c353d3685f141aae72f52666827943fce0c1706aa827c43eb20c85068382c1c3db60ddb043d82fec130e08c9057c82d9413497a6d8b739d924f35a08970bfa85c643f8a0aad21d65f1b62e323c80ae36c2b94e5ea0d56a636c30043d9217b10fd8821c41bae706d05729cbd416ed706dbdd68232410f61edb0f439deb43dae628d05bb5deb616ee4ccd041b835546bbd7bad8f509e2142fc21ed6a5d6c357c3cfe63aca9d6c5f84165d63ad841f966b2875b16b10f5d87b6c2e8e0d2d049682d0c1b3a340504d15e6b6889a71ccacd6c30041c7a632d04cc836641732082f0ba782a3c965a66ad05729cbd4145d66ad8f6485c643f8a1f51385682be41bf60bfb0bfd87fec15b61edb06ed85f6c2cf60d0704dd829ec6a8a0c850664827a4587570ad861a8223cec92672d38e68c87c1a9e0de51611827c4131d672d98af9113413460d4f05a18d93a965b1ea13c4285f84111d632d84d692b34e59a67cd058a820942e3239d10f3783004186a422d0fdf8287c13e20d550fac829fc15920af9397a827943f76087b054f82b6c3db63e41045c8336c180e0d070bfc8c7c2845b1f513616827c41c3d6c2d860087b2415921fbb043d831ec15b61edb06ed8336c2cf60a3b0bbd826ecf0921f3105d482f44188208d926b459f36bb9a0daf063f85dbc163e76490fe28345413e271cd109f826fabb9b0aaf3b2498a34d59a71cd2e66829fc2e321fc52f468e95c5ead71cd85899599416660cb3211a85ccc15661f6b068d8256c187a596104d18354cfb696acd868a85c7a959b4ccd0bbf5cb363d4278850bf0832bc2e327c8cae66c29bcbd1a166ea666c30d42fca72f4aa66c37ec3ff60adb0bed8336c2cf60a7b2ac45c33610020e31069887f041ba17f4d868d87c6c2e6616b3152f5dd363d4278852d3059d362fa61ea2a3a6c2e749a9a0c3cada6d4934173a72f4a5a6c30d4182a72f4a9a6c28f4783e0b12a1a6c7fb4a89a375f3c265b536fd1a09a2a6a6c28f416261f6b057585ccc2d661eeb052d87c6c13463c1f0f515853616260b33065985ccc15661f6b068d8256c3fba09a30f518330c7c316a4d840e94934173a628ca926c30f4680a1f6b04d187a8c2e661eeb052d97a12a89b0b9d1a028e27a889b0c7922c65e136147a083d061e85e743f3a62851acc85ccc1a561feb068d8268c3d461ec312af824f410fa0e5b0b46822cc12565c08a9c6c30043d9216b118e085aec18820adb047888352ab1b0c013946838f28b1b58850ff69599416660cb3211a85ccc15661f6b36405fa36da0a1ea2af46c26b4ad1a668d3dd4838baad1b7ba90fb759a36186a081536065ea36148e39d936fa5aa3613763dc106a65ca363efa09c105ec58a36186a0815397a5f2363d421fe128a08336c13b60adb06ed87eec16f6097b384699184b109708d8f64838bc988264613c2482ea43e12670d05d782874e5e9670d861a82b943e9209f1049785f94175d730d861a87fa4103208b51d1485fcc10160c0b0b9982acc1366168b0fb58346c17360cb306f58356ca81a08830f518268c5f92660d0f5096fd4155d660d85df94834135a0aaf39fa826fc5ade0a6ea906dd034b81a26190bbf5f0363ffa0d64ae06d9ea4d81b2d6f0f3753036c81a0b12ba06dd4141c5d540dbc0682abac81b337305298344af01b3f490f518268c5f926d052dfa87a845b1609ad33fa98fd414de09bf1fdb8fecacfeb1f3f0b3787f149be95bf5851e82de4678e2768b9facd62c5b162a4eb1fac5fd4621e4df505e285ebadbeb65810564537d618021ec9071e923d4176e617505ba85dd43eea17df05a682ab43f0e0c47056d8376c2cf616c704dd8a6a42d620ab10ba8925d417514af58f84909e2e5eb6c8522628c37c60f142f58659837aca2e95cf5863c8209491ea4f750600838f413320d990ba7905d42df148f5860087b242e221f11054b82ab4fea223c1045853dd6176e7775adba82efaaeeb0b132c9a934d417257b758bb18eec2b6eb0c010f64838f4155a6db13fa885dd43eea1f87062382b6c1bb6167b0b63826ec53520ab12c20925d61bd209e90f76545d67e9243b4b0badb6c4177d41759e4a9fd42fceb091d19088320c3d06083d06f58ad4c1566080b219a569d62d920c350ff28fd241b0616830f75827ac1bd60beb0b99822cc156609b305b985bcc2d161f8b06658272c18d60d1b0b398342c1916099b046d8202c12b61eb3055a85ca47f326a60b5dac3874f669))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2659109c5678e155a0bbeb4f1d7b8c2f6a0bbf28f1c2ab4101a0d51354685ac2bdc756e305df82ab4101a0d4cab71c7b243f0e0a47056d85f6c2cf60a7b149c5cb8e10020e3d055e87af418fe0aad3cc182904101a59c306a69a7e418420a47072385dbc2fb6083b351e829ec3e4e0b1f21a1969029ec74d4d05bf830043d920c352b4185dfc88860aaf3c4282054e4c6380d0fdd831ec15b60ddb066d859ec13760ba90bb487c24940671c30f3787f14a7da0e4d06269198c18820a410f7882544834659c2a331c5f0417a22c492ce187f647e6972638600838f42f6a08750b5a826d41a2a0e15232e8387c2d3e5a830f3794e8c95461f0d06268223442126e79062087df41afa0cdb04ed82b6c1bb616bb04838281c15620a850fe885fe2a7471ec9052087bc4141a09512ce19068c2e921f0905d4859ec15b60c3b350182f04421217990b7e96e0a83471ec90fdd821ec15b61edb0b3d828ec17520bc10bb485e64e3862434a551c20041c7a54832e619070c15b616bb0fdd82bec120e08670ba495634924616fd07019210cae4617c12ce183904c9060b430fa18261416626422ab91c30043d9217130620909e42db609db0f6d8376c3d8e17a706f682fb42cda096d056e837a410a61f310b6982a4416866482a491c38f4f3060dbd06be830042e460985054282a44166264230620909e42db609db0f6d8376c19f609fb0f8382a9c140e0be90fdc85fe415ba0b230fa25908e10021ec90be09670c16820d4132418330cc786176905d4879ec3db60b3b0b5087f643cf2168b0b9996f0e2fe60cab0f758296c3eb6325eb1e1c5b24147a71c31f9a824e4197a778306f587f7415660c5d125b5670e10020b8111e882d82e38716c90b4596d244bbd41c3860085b243d920e3d066d859ec11f61efb062082ea42f82176905e893cd43fb20d0305dc97824af395cc3860087b241c7a0d4d0bbe9e60c2dfa0d030701985f43cde5f43056d8336c2cf66371279a57d0e2d761fbb043385d241ada0b6d0f369cd741bda17db0f6382f6c3db61e7b29f650d0e2e464582bea1c25fc16fe4c43057285ed4162a0d15070a9250cc8866174b4a1d990c78dd49438457836fc183e0c9f35269710c159a628d1e379990c7f6e0a6eb321c30d4147a6a3d05618230c12722b53065e9de0c19aa2c9f06f55710e3e7e4d4d3d415310e117e64433d46946c2c88709ad3c215110e103a474cbc21c2b349a9a5282b421d2a0cee9948438400828f416825b83072c832f41bea1eeb0b99820aaef070a3d0589832f456a663090f7556e0e147a7d8304d187d0c197a30493e4887baafb070801068d85c6c2e660ab305998262c683d4583858a8290af3070e3d0b8985c8c1486210906938218c18c67e83856d94a62bd0708011a1c9f024d4797683b341838f2ad070b15250459a0e3efa177d05e05ea0ea50608bead41da8f41272617ca541c7a84f10a4c40a941d1c74b9061ea13c429e982b90708cf0f4b8357c16fe5882aa41c322495e9648384d18f3bc7ef20d1aac41c303c2e320bb7041f9fa7410020c010f64830d41c7a0aaf0bbf9e214102a6efd3d468e03477ea1fbb043d831ec15b61edb06ed8336c2cf60c070b63828ec1a0e0ca704dd9300c18820a41050687bc4169a1f0d04de9a80c3cde3439250182e042ed20c2105d49c8f4fc496a0384a8905e2940716c91e148e3042d861729068d831743f225af0a601c5b243d920e3d0be08223419120b4d047a83034137a16fd34fe879bcc7fa0ba90bb482f445892170306dc82fb415de1f5d0fee8317410ba4cb50b9458ff63d9217230f9482bc42eaa0b5115128cad42fa20b5d0bfc87f0c4c9169fd84008e3042d863389068d839042e666af11e775bbf618020c35071e821d42d6a09b5068a838541c3e169f232e90af4ecfa17a9057898df43e1a088d06208336c3fb60adb041d87eec16f60907046385a9c124e174904de85bb4181a1f6d0676957641b3a0a630f3787f74718216c30bca98e947129637d871e85d34169a7c3d06068336c3fb60adb041d82dec114e092704de85bf4bcfa1e6f30bed21a43f32243526ee579f62e26172305a896b62ecfb1ec93c3e85d34169a7c3d066d8276c17b60adb06ed85f6c3f76086704bd82ea43e1217490f3682db41ada735cbc3ec30041c7a17130f868223418824279066d85b6c13b61fdb0bb487c2415b61edb06ed820ec2d761fbb04838231c19f60a070bd38249c2e9209bd0538830343e9a7abd0f379baf416620be90fae82b7415da1fdd04298367415c6176cb75ec38f43e621fd10bfc8321419fa1e84bd5ec5b24186a3c291c6085e542e520c5d1a5450af63d920e3d0520828343de20b4d0f86974f4137a0dbd18249c8f4fa7a473d056d859ec17521f090ba4821ec3db60a3b05e082544b479473d8f6e87eec118e0dc70ba485bb43eda0ced057185d72fa7b0e512c9e574f6104e0a27056d8376c18761fbb05bd825ec9739593d86de8c124e47a0bc1051d838ec12761edb06ed85f6c10f61f7b058382b1c134e55d92d1ec79bcd47b48690fcc879e2e47b179906ec879e490d21e6ebe1ec30041c7a0c410be08223419120b4d0606907742e921fbb043d831ec15b61edb06ed834ec2cf60c070413832ec2df60d070653826ec137a0bd90b7e9c7749bba1e6f151282d44190a17d10bfc5377610020c351c6085b0c3f32179519c482c6c1c822548b8eec7b2417520bd1286e50776186a0e3d0578879b416da0d6d30ae82b6c117616bb057d8241c114e086705ec9cd742fb61f3b07038389c137a50dd0be882cc415de17f90faa820e4190a2ec90f37543762e461f310b50833443fb20db90ffc82bbc2ff20a8505a187f0c13460c533ab48346ae6bb16c90f6485c4c1af609c70fd382ea43dda17690fae82b743fba0853062e85b4c2e520b433a5a85fcac2bb1ec9071e859ec104e529905d4826f417a21703279a51976180216c90f6487e1c108e0a47056d87b6c2fb60cdb0b3d828ec2ef60a7b25ce831042f82088d064485d2415e2) (ReplayFast.packedGroup 6 0x762bbd3093fcaac5708010422831141c421738ad15c20042d920e110488838c2a45709cb0fe585ccc136616eb19f95b0ae186a08153fd85d0ae113a7a8d05648b7642e9a1fbb056d8336c104e0c01071e82834181a0c410646826f29f970c3d3a92820f2af975bcb1d1459f2e186a0ac50b62838bab79717f304058302c2e660ab304d98346c1bd60d5b20e55b72ee5ea17ed39f95d72e3e5a4152aae5dd7c4177d65cba7f9822fa8b9716c9061a82ad43f2a08550b948d6643dd161cb86749932a83971f2d31658b7e2bd971ec90b3d8d3c29d970e4b0fa590992ad97080106bc8fcd414ca2d8b04109670a95970c350faa820e45d9162cba9a68268a85970c351fa487f94f9aa0beb15c48fe62a9974df1041e5932e2d9240cb047485ca410167fa5055987e2419665508a065dad2cd24a774b0b35833aca0c9774b861a82c4c17960ceb055a85d4c2fb96b4b861a82c4c13960c6b0fb595c8286971f1d3ea5d1e94ba97531d1c06822343e1a1fbb053d8cd5415b617db0f7d87fec10f21ef8a8a5c30d4b8165d8b040c85cd484960e17049b87e3c3f3e3a2904058f0a41566088306f59262c406a0a5ea125ce0343f760c7b056d8376c19b6167b04dd9362c155a169706db9012a909708c30b3e85c12a0970a3d053e82fd280973a290bf98202c181617330559826cc10e61f8b068d837ac1ab65d8131c587f7c5f91638bb5528c844406a0dbeaec5c7f7c3e9e758aa6c5dbbc41801758b84bf9e22c1106618b24c58297c170609dea4c5c3004fea20aad28a95862e73a2380d36d887eec15b60cdb32458bccc117e0c35101a82e0c3dd60baf0b99827e43df24de1116a8272cc4120b9f05f79c22c2e3d648b84df82e0c3ffd788b9a1c8b7a42d2e508aa445c29541609708b8faa9202aa1170db727f9822fcacca0d5f0557830043d920c351c0687eec10f60c7b056d87b6c1bb60cdb0b3d823ec1476177b04dd85dfc143a72f52666830f4107a09e5070f836743eba169f04f882a24f4161f3111a482ea417a20c41048682b6417817a0b860087b242ea20d5105d48310417aa0bd105f45f02e9812168cae05c3004104e0927056d820ec3f761fdb0564833243de23034a405cee541869700b8b64830d4162616e90f6a87f7410ba0b92a7f9c7b24151a5bf339f985aa4d2a60e0eadf9c7b241552695306fb5cfcefbe60c0ea9f9c5b24cba61728a1f9d96d410017df38f6485c6492a61f290bd4934ccf5e6097f28769dbcc15ca17b504da82c541a2a0e1539799becc2ede6099063f5dbceb3c6787330e9859ba8de71fc529f65ebce159a4d4d26799110c2efd72f3857285ed4136a0b15068a838543ffe6fb2a679da1cc18020c35071e85c4c77ea097f3d4182bc4701a0b7f0f3787eec10f60c7b138885d543f8a0b51056d87b6c1bb6177f05578cad4e2660cdb055d859ec180e0c8706c38369c14760d0704dd85e1cf10a081505ae839343e62085331399670c2f820c4104188fa54ed062bdb0fea8387c1c4a2109051991acc1a061f650b4f589ce10020c01052082d041c820c41324185f44168617f913245e1ce3f8a0b5138995a1ce15ca17b504da82c541a2a0e1504bf82dfcdf6709ad3af18200418020e3d056693534f5061e6f070f82abc2d3e0af105a89e214ae661f310b58839348d660a4105a0839041a825bc3324185ccc1686168b0f3c820e415de17d1235c831043efa4d79066d51ace1c7a54b304d187a8c16860cc30fa18e4a415de46b90bcc87df4b70616fd1084552ce1a360b1b3ec185ccc11660e590bf9832ac3dd60a5b0fad831cc18560df5046682144703d5733860085aec3d7609bb056d87b6c1bb60cdb0b3d828ec2ef60c7b0ba492e7460694d338b648b7a4785234390b949cbb4119e76d304d6938cae26716b104dd8376c18f60ac9066483224a7194e33845f9574c159a16c31c608346c163617330459832ac3d5608cd381982bc415921fbb056d8209c107e097f3d4182dfc4e220aaf2224830d2e067097f3d4182bc415921fbb043d82b6c3db60cdb0413828ec107e6bd305bf89c42d7a70aaf040083004f10a616505c09f60c2f821799062083944729155d3b0e982efacba70c35159482b541a360ab50b99829546b323b84b0e9c5d4415e20d5d161182b241b6a2e84bb69c30d415ca17b504da82c541a2a0e152e699f34ca9a60c9f3a698307af9a7081d2da65734e186a171f05cf9d34e2f2a2194aa69dc34c155a17510b5887aec15e20d5d37405c34ebea60caf054f8287cd2867e52afa9c5b0c71820d1b058d85ccc11660e4b065587aac119a0aaf0400830d4f10a616505c09f60cbd060c21062c9ab342fde0c25046a8fec2b2a708cf34a9c7a5c92a70bb738a9c79fcb8a551539b90888847ab14153a22190202fca70c35356682ebc173e17950fcc9a8f4cc86083904d1895441a360bf90b9985e2ac4a70d510f788f102f8a731510f515714e1abe1719041f9f50c117e097f27b19564c9b260aad2dc99b64c1c7a171304318318c157a1ebd06d79204c162a082504469fa0c5b815b93871e83544db260abd0f5e836bc882608250f788b08adb27568305575364e18fe568306575564e1c7a0c793c4293f8c3e1a0c4d044687e3416fe4613057285ed410ea09b5068a8842416fa1f7d06be9ca4c177e6a9386a895bc42d617293860085b243d920c35058985c4ca9060c41213c8336c2db609db0bb482b6c3db60ddb045d85aec3f76090705a38219c3d8e0a0706a385e9c2d620ab10ba48333415221fd106f4829c41c3e17f904d682a14b99a0cd116f48f0a4b0d21f990bca838b4b1c2172906ce859b410a60c3d0f34827b43da60d1d050587b8c7d5e227aa309c30041c7a3bf504de87df45672080105209670c18420bbf061a97a3464820e1f06f29a8f2882717b521a185ac4552a0b26a409c3004a9060c41066d82b6c3f760d2721a1833229fc70c352224830043d9272e334f19520cabc60cc90fdd82b6c19b6167b062082ea48cc648693af1d7a34177d55e38bda9678c177e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d0ff79edd43e3d6d87851e85f9cf6ea0816aac3d3a1c147a0b1305fe8274c197a0e6305c98296c2e661f6b1f025fa1e147a1fd73dba830da9d0f16c9051e937ec850e0cbd0bb187ef42fde0ca306f19fd3413922984a143c2f8c2d3d7c87860087b242e221f1104488215c13ce0be7040887cc42d761ebb056d87b6c2e0e0827068389c445c4a16b504da835142ef20c84a383c30043d920a3d058987ad4176a1fb52403828442e221f1104488259c122e085704f382f9c10225c0726fd9281c1a4a1763065e8278c17c60b93060b8296c117217331faa8346c15b60ca3048390c12940f41410ff389c443eb20827161983212b80f0a3d041182ff42e8a0cbd0f8385d8c3db64141061389c42900f500731fd5c01ebcca29a8a803c38f42e26094306a182dbc13de081114d4859ec3cf62545056d87b6c120e1f07134087de4168963fb8408917ec53517dfb8fb58346cdbf73e050651537ee16260e5305298d014194545fb8b3d825ecbcca0adb06ed929942f5d51fb867a85a32c3f71f1d060892beca99a2214b77dc275cf5f61eb6bb7dc20041a820e41070251bee65720800bd7dd6fc4d5015afb8b8982e9cce694afbab4189c4471e23f94b17dc5c342d1942fb938888852f9f70c35051e969ecdef61f350f518268c8d0a524d24009e1342e6608c3069582e6c463e0bfd0bfe98deadef77d7b041e96e043ed608eb067585ccc11660ab3052d8206c3f365e7ab1bdc5a341b5a0c12bebddd5ec187a0ceb2f1591d52eaf70a3d058985e743f3a35990b99834ac17360d13048982d8c1b5a0dd3233d579ee1626695506898258c16c67a3505c9519ee56a67a7b840185a32b4f7080105ce833d4187a1f6b0475833ac2e6608b3055982ccc13560bab0b9587ab43f5a168d05c68250414420b80a83dc7bb41bda0e330b6e5feee186a0a3d058982e4c7e1a0a5b072d85ccc11660d1b0465835ac13461ea30fa1832f43ffa0bfd06b28f7ac11aa39b90fee596ee1a6229df116f5e6eed376178938dd5a6eea9760db725f65c6eed57662baa8ddc7ac411ae09370f9b87edc10ee16770b6b82adc162a08250b8c95a0cfa956abb8f648259c195268432ca958aee1b6e1ec934219654c1152083f04679972aa9771ff705b382d5c2eae1f770bfb9a10c9fe570bb840085b24186a53eb040a9f06c8db6593b0508838441a220e670fb38385c1a2e0d9705e48359c192e1f172ff585fd416363b851c87822cce3d61ee704259222ab27716c9381d8e564e5da3c290fee9b8ecfa0a0dc9298d5b8ee100216c9061a9c7ac14aa0a5d04d182ad42e360ab312a985ecc3d424c3b0b94824043e020b60a61dc5b243d921fc93e8d9654c11520ca90b54920ee1a324d32b81dc5b24186a0a3d05899386cd0867d1b2ca985ea4bfd60d1b058d85c6c3e363b850b99822cc156616b30f899c7ac166617f3072587a6c2e16098b0fcd85f2c15d617290fee8394c2ea63a55055a82354144a25851486824f418063f35139a51b6e2d920c35051e82c4cb0b609a30f5185f4c9cb6555b270d9a10cfa3659530bd493d6c16a60a530ba1957ac2e6609cb05cd82ad4142616e905fe8f5bc2e514f5b851e82c4c1726666b1acc8396c127a1fbd063e85ccc1166168b05cd8386c13366c2b12c2820e41245555b851e82c4c158608c305c99de0c14b60bfd0ffe85cccd47a0c9b05cd8338c14254e5b840085b2414220e670fb38385c1a2e0d97070085c0410520d67064b87c5c8c2217f51c8785ccc3dce0db3056182d8493c1585b84008346c1636171b0f8d85ccc11660ab30b5982ccc2fe6090b072587d2c12d61eeb0f4d85c2c2fd617b304c587e6c2f96729b05088399c3ece0e17068b8365c1c02170106b38325c3e2e0b610b8c85fd43fc2390f06bc82de43dce1f99062c85f9c6eba0d15051c9452c178a0de6b94dc5b24186a0a3d05899146c3f9209c9046e85ba419d20ae92c428d664156a45cb04a982d4c14aa0c2505099dc6c4e6a0cbd06018fcd2ee370801051e824f44b0a56cb071c829e416c20b4104be54c6ed08617a92ca99f46e3fee0b670bab837dc1c1e1f770bfb9b72a8a370c350589833743e260833055a9486c9c363599342185ea4b2a60c0ea70dc7ac412ce08d7049b87cdc3f6e1eb7055b82d5cf75209d6a90dc30d418aa0db71acc5f06e90367feb0b64820a4b4561e7306b985ccc1366096b044d937c2903716c93ff582f24b4563d992ff55ffae1b6e6beaaff5c28f4162609a30f519c7ac6f0a7d050b9994bacccd56bebac428e4ccebda2198a9f5c7b5c3e5e088f0b7382b9c2dae08af06189d8aaabd70a3d04b587bac197a0bfd1ef58c7cc142571eb851e82c4c1aa60a530ba187f743ed60ceb057585ccc156616b30f7587e6c3e360cbd14f88284aa5d70a5b0fde979ac17257ceb840085b24186a0a3d05898346c1636171b0f8d8226c2e6608b3055985acc13660a7304798222c2f160c4b072587d2c14b60a9b0fcd85f2c15d60d7305c987f74106608dd0be98374c6b320ab50509831543f2a0c6906fc8338c184a0d3107189c334127a1fc11a1a958aabcd70b130fe98274c55ee35490509599ae3d866fa913378206c18467c52a535d85945f29726b850485b443dd1626b84d6971acf8d717830557571ae10020c35051e82c4cd6566aab071a834d4182a09e5040a85f9415ce16d7047b9d72ca1da3959061e820f4940217330bc58312c3dd61e9b052d8bf241636171b045982acc2e16084b054d87e6cbd561f1307298354cb2020c1305fc87f8c160a2551049e85d0416b15eab8b64828f416260b933eda8374c14d20c1324258338ad5570a3d058997cac187a083d1c59922ac2e660d1b05cd8268c3d46091306898294c17fa1fbd3784522ae16261eeb052d82e4c1ca638c9264057cae16261f6b05759af442e6616b30f758296c3e367f90b595c30d4147a0b1304498bf842d5e1f6b0475833ac15d608150b99822cc156616b30f7582a6c3f361f1b0689984ae13461ea30fde8cc42bc570ab304b187e6c1a25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa53073196494194540f7851e82c4c17260ce304e98a242eeef47b7058955dde147a0b13052d8396c12b61733045982acc18d61f6b068d8326c17360e1b06f5830f4107a0d1307298374c1cba5177049e8248c5ff15177851e8cc44197a0ca30401898d2dcef08010b64828f4cd6e09b106d882ec41c521fb7048087c04156e0bd72eb382924162a17193cdb9b6dc1a264fb7052d8256c2e660ab306d9834ac1bd60d6106c682e3410060a7d065e53ede16266bb70b9987dac8f6f0c3d041e8394cf56d6bb78fa587bac89ae1fd70fac8aac43fb208b91aca5b6de17361f9b0b9982acc14360a5b3d6b5e6de12260b9b0bcd85ccc11661f4b05a582594186e08b9155885e643eb208a50feb59ade16fe62b7045f5eade1ba60b92ad5bc2e6c3f36173305598286cf5ad62b785899695c91ae45370b9982ccc2fe60e4b0fa5838ac3dd60a1b052d98cdc1226179b0fcd8216c11660ab30b598206c19d6171b0f9591cde187a083d2d9bdb754e0ca6dd7361b9b65c17256337bd6b82acc1456172b0fcd8344cdcae44d706129275a8a6f0a3d058987dac1a360c9b05cd830f4107a091306898374c1ca60b9304ad82acc1bd662370bb1832f4662208030651898d44cdd6237851e9689c19c61fbd36fd5b0de147a0b130725838ac3dd60a1b052d8289493ae09130bcd87e6c10b608b3055985acc1856081b067585c6c3e560c3d041e9b754dbae0b9306a99ab9c1946093d0bfe9f02c1b196dd7851e82c4ca1ce17d3049e8328cf3af087d0b4697024171949d78400828f4e5ae7ad7055985cac3f360d132d13832f414fa168d360482e32f5af0ceb0b8d830f4b3ce083cb96bc5b2489ae0d130bcd87e6c11660ab305a58a43419d67ea505525135e147a0b1306b185d8cc5a948d7864e87dfc2dde2fe10fb5823ac19d61733045982acc16660c2b0b9587e6c12260d1305319b95c141e17192cab87a7c11722ab10fac8336441e2091f0b7e85d8cd74959578fd282f8cd74a17630b8e8247c701a0d5504f896c12dcaf080137f89e3b412924ff105c683304a0955a57840082c54122a0a1528cb85ccc166617f30fa58286c14b6605737f8825241c9270570f4f8247c18124c96b82bd2394ddca43d4b02bc2c4c141e35b90b7b9665c2f361f9b045982acc16960a6b040d833ac2e360c3d041e9b754b3ce4d970f899b65efece6ae6a6cbc28f416260b932873824f42ec662e6accbc2c4c12260d1306f190692a32f0b130fb582e6c5fc20c3d041e8244c1a260dd3072982e4c12b60d5b0559826cc19660c0b38328d6e42dee0be30bb18ad4a992f097105c05d25e16260a8d338b87bac1bd61733055987dac1736095b17f0830f4107a091306898374c1ca6095f05c959c5e2cfe4c6705cd85e6c3f360c5b0b99822cc156609b305998222c1c961f4b04b58286c14b6170b05a5829ac10360ceb0b8d82fcc187a083d370b8233cb42d6e178f509e9843fc22ac30408834bc15ce5754ad0bc2abce3ce0d5f04af9905aa42f3195310bcf25416994217844687c34189a29b118ca8b9e43fa226a4b20bc30041c7a4fe705ba85dd41a2e17170f9b832dc127e0c6f36ea95f9c2fbd4fe78f3782dfccfcd57e7858e99dc2cfcf6be704b39759c113a51bab5f3d779cf90e7d6705db879fc12fe7afb05df5779e3d6a0bb505db87a5c2e2679e70fc99401af3cf1e7f38035679e147a0b1306e99f19ae3cf0b15048a82854bace5a6732b3828f4f6ce54e7049e85a5cdbaa6ae731738387ad5cf0b130f898354c12460ca2b173c5b24147a0e5d1f02821a419460c7d0f525539e147a0cbd247385a5cdbaa50e73fb35239e2fde0a2526925439e16261f130be988242fecf16c9051e82c4c17263f3906a9833a4f81a0ca2bdb3c28f416260e5305c985f4c19461fbd0f619f59e2d2e6dd4aeb3c20042d9209b106d88292416ad6567840085b24147a0b13064a8285c1c6e1fef0f8f827dc1cca0965060482e0416720971049e822945d6a0948ad33c5b2416260dd33133830a419b96267851e82c4cf8cf0b9306a98a74419454c678f64828f42e260913068987b8c14c659a70f4a82654189e085f046f85b7c165e08ef0fd782044d74e0915050a8207cf6ea089eb5d3c28f4824e081f0bb1832f417c6089f045c87d941b0e0b87056d87b6c1bf60c27217d5669e18020e3d3a53826641b320b99067382b5c3d9e0a8f044785a3c102242a7057c9ea9e1bf60bfb056d87b6cbd960d070baa931a2854f0a3d048a82854131e7b7505c75d29e18021ec9051e9e89c108217b10fd8821c418e20d37063b825dc3dae0dd70beb8cee4b64e0915050a820dcf6ea0a36ad93c28f416264127041b8358c2ec60cbd04f182f8c17260a37052d83754163a1733047287dac1b0e0c3d056d83674118e08eca093db5043eb216870f4382b6c3db6082705fd89c4474917a27b11382abab44f0a3d049e8278c17fa4dfb33c35889e3d920a3d0b899d31c3d3a099d0bcb87edc16be093f047f85bfc1ade1eef04089bf1c122a0a15068f9edd4133d6fc7851e82c4c9d8e0d1f06b185d8c197a09e305fe82f8c1726099f052d8256c1baa08b9058e85ccc15663f550ff58346c12960adb0651828941bf608c70f6182be411da179905388aec29d8f0c010fac83554a68e0dd5045c82be41bf60bfb056d87b6c19b60d870f43833942f4a0bf13d825d31e16fe083f23839f21cd70e097f0408917ec968e40c705775831e3fb646f2a063c79bcae8e0a3d070f85d8c850e0cbcaba3c3754117272a51faa8310c10867a24a5a3c349412be4946a9a3c30041c7a7b61057c8c6541a060cb913888a404104e0c41056d82fc42d0e2b00a4a3c5a5c147a4047065e836f41cc61fbd2d2382bbc3cde1f5906aa9ebec7b024246ad23c5a7c16260de305c98296c2e667dfaa123c375411720af906fd82fec2ff60adb0f6d8376c19b6170704138341c194e17872e12829d2808f0a3d049e8278c17fa67871dfc9bbec9bf5678785898338c1726334d064d5ae1e122a0a153f439b61cab0e) (ReplayFast.packedGroup 6 0x1789060892f7acc7f1f871aa79ea32f47f1fbb053d82b6c2fb60cdb041387fec45a9423f840085b24186a09c9062a82644e19a0ab5071882e149cbd583f861a85f9413ca169f070f95334dd89403f860087b24701a1fbb043d82b6c3db60cdb0b3d85dec18823e8505d452f7e104a5d853bba54f7e7f2a7d4ab1efc26b4181e177f048e9377adbbf0b1d2e7a5377e186a0c152aefcc8443d060c831c3c837acb7024da50559956d410165b34a0efc5b24186a17e90ff482064183208b5040898b7c1b6e1729040582acc1bd652df990885dfac5bf5cdf05ab8209486955cdf8b6485ca4af9617f31e1485ccc104a0d1b05cd8268c81be177f260685fb4fa9540df84079ebec19ed5f5f861a8220cdc4a7a5f3b2f92d7c18320b572be596fc4101d4b5f861a9f57c16ae0c15048e9aaaafabf4bed06075757e2fe6080b060585ccc156609b3068d837ac1ab66aecb4afc30044fb20e31052082b441882088d06c485ae42d414e5fbb7d89d22ecbf0c350b87835dc18324becbd2fc5e24bb0a4afab52fc28741706725f861a9eebc3e6a08b5071a834d42d2e0db70400828f416264cef26cf8224c5fc26ba50fb5823ac19d60aeb0b99822cc156616b30f75830ac1536172b0fcd87c6c3d4617fd06c685a3416825d9f04d691bdabb3f51fb198885dfa9b3f7d1f04af828f416265b1f1a1c8b7a4c8120c3d041e98a7c13461ea31c4f8354c2fa6231f0bfe996bc1726168d052d85ccc10564c093e7d85dfaa53f1719060758a7e2d920a3d068d82c6c2e36315f0b99822cc15660a730bc58312c3dd66dd50425830ac2e560cbd26049f6bc2d1a0a033b7d85ff417f20a45057490fcab63f6ced1c4f935341a363405041e85cccef5d7d1fb30f9947cd9da4d4d061e9e5bc1079651f8b64828f4162617c906148324c3d26621f04d187a8cf03e7fef230885ccc1a561f6b1ada5987e2d920b1323f785f2418520c930f499d07cc43f0d1b0f8d85ccc2d66096b05758ebc2e83f0a3d0f518e304ffde781f841e87dac19d61733055987bac2e56283f065e5ffbe636a17330695831ac3ed60c3d2744839728fdf0b131a1c8897c5bd20c3d041e9b7bc13465a8906a99f224c5096def8400828f416260d1b058d85c6c62be1733045982acc14e6178b062587bacdbaa084b061585cac197a7daf06c682e342ffa0a03058682b043e82170507028354c17f245b50f688291299df16c9051e82c4c127a496f24448bf84187a083d29b78230cb75e09a3054a8346c1636171b15cf85ccc11660ab336ea831cc1096172b323782e32a6df16c9051e82c4cf2de0c290f4991d841346087d05c68a6d41a55796fa1a69debc2e665848a4b7da1bc118609a3068d82c6c2e361f1b0b99822cc156616b30599838ac18e6084b0b9582bacc8122fe1061e820f412be16c9051e9b754b812168d3237c79f43dea1705053483142d0df57af068d87c6c2e6616b305758bf84187a083d04af9debedbaa6cecabd7c84142cfe095f36765eebebd5e177eadd7c28f4118609a312a885c6c3cfa0ab334705f6be10020b8105fa82c342d1975af851e9373c162565af851e82c4c1a56172b0b9982acc3dd60a5b0b8d832f4f3f20b92af57c20042d920a3d04d69493cf05e0e110588824a41a520e010b8082f24d65e091305cd85e6c3f36085b0b99822cc156616b30f758286c14b60c2b0535833ac2e361f2b04d187a8cda0a534d237b824f42e860923072e8e2cc17b96b2f851e82c4c8c5e0d1b058d85c6c2e6608b30559838ac3dd60a5b061587aac1536172b0fcd8344c89ae412f2d6782e4a825f0a3d05898294c1ca60e630416832f417ea7a7aa317c28f4162609a30f518274c17fa5c2f052985d0c50920d12ae17c2c4c17262b53052d884141186173319b95e0be147a0b1335a78244c1a2668cf2be79aaac19262d1504e58372cee9e17caabe7c20042d920c35051e82c4c3fd242cf051487c04ab9e09a30f518294c3f7a4dcf84e982ff456a555cf851e82c4c1a360b1b0b8d87c6c2e6608b3055985acc1c56096b0f758296c1536172b05759135ce59e1f132d67c278c19c60a7d317d5cb3e16260b9307298cbaa859f095f05898e8a4af962df90bf98f0a413a6173314c293034134568cf8b64828f416260a9d0b4e8224c17ba1f6b047582bacee9f1733045985acc3dd60a9b0f8d984aad69f16c9058982e6c2f361f9b042d85ccc11660ab30b5985fcc1c561eeb052d830ac17960ceb0b8d87cac13461ea325279393c153a169d05ee5393e12be0801051e94d3474520901237b824f4f3ad4a4f968a8bf84d555524f861a82314198a0ac50b6287b14196a0935059a87cd4e92e480f242782edcbf1d484f85898284412ce091705cb97fdc112d5f8fb0479763c132e17b70b67838fc12de16af17f0832fcf3ee1f6b0bf085ccc141e0b3336c75763e12be498eb6c7c23ac19d608b30559830ac13e6172b0fcd9b95c1a25498fa947822bc3e2e0d4f05ef82adc14de72f73cfb8296c1ab61ea11edc85ccc136616f30fb58302c90c9528f8b649723ce11e0bc9257b5723e2d9208d70f9b837242dae09d73cfb95ddc2fc262f734a09759ae11f72f719a6914dac11f091305cd85e6c3f36085b062d85ccc11660ab30b59826cc166617f30fa5838ac14360a5b040d833ac2e361fb30f9582fcc5fc20c3d041e820fc119e095f2207822fc2d2e08010b6482c4cc41e0b930be99b75c19466dd50f66826c41b6209010f8082e3414920d60b107c28f416260d5306519903c3d420d8d0bfe9ab9ac81f79f70f375103e16260ae70b6b96cdc115d480f858985c541c2e09370baf8297cbfef45370b9982ccc2fe61f4b07158286c14b672f7048985e6c3f36085b062d822cc156616b304d98206c19d6171b0f9582fcc8e6d79f784af85a5cdcee16f304f982fcc2e660ab304d98296c19d60c5b17f08244cc5ee0d12a37bc28f4197a0bf50bfe85a3295ef5777397bd8bdcb56e0d12b17bc28f4162677770fb5823ac15d61733045985acc3dd60a9b0f8d9135c81ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7f0bbf859fd6c428121509085a5c10020c3504afa58841b0216775f10a4603424317670faba588302430d170f9ba58837c430ae5058a8245416ae1fd7060c8247575025d66db10c7e5c10ee9621861a8257d504217e9040c8306414321735045a8e8a42fe6080b060585ccc156609b3043987e2c1a360deb06adb30843e5a0ddd0fef825fda842bb40e610f60843fbe097f7010b5086149e17cf0bbb97604191e0b4f058a82094f5f5d8218fef87d3dd043321135766a0878e8209ad0fa7a1f043fbec02125f6b8086107efcc1060770086110632110f75837ac2e660ab304e587dac1016095b63e0830f4107a57750572820fd7981c7c18bf6973d30f838cc10fefa73042fda083f69e08220c181e0b1505bf825fd1601d3c18b64830d4147a0b1326a697bb4babe79bb51c0acc043e860cc37e608243c161efc8105728d6e515821ea31c949d6bd1d820c23066a85f4c197a1fdd0f75827ac18ba0dcd0b99822cc2e521e7304e58342c191608cb3935838c4156a0b390fb48dae31d8308010b6482c4c17267fbb052d8396c10421733045982e043ce60cf30720838243ed20e30c560c346cf9d617330b6687b341b9a1eeb052d87d6c703dfcc1858aaf30616fe097f7e406730682a6ecc18fefab306642233494c0063306186a091d060ab1304aa02085d0fef8e1e38983d8c1044187f7d86827e74ec60c5b24186a0a3d3ae5948ac1a7a173d5ba0830f4107a33f31c5985ccc737216f3064d82e6c2dd20ce9068982ad414921f2506716dd0615d648b50b59aa1043e361ea2e3a0c5cb43e5a097f7aa06ed062fe6080b060585ccc156609b3068d82e6c1bd60d5b40c064d0613960bcb5ea085f2b86831f6b067582bad7a831733055985acc3dd60a5b0fcd87c6d0301f541841f82dfdf501d54186bf826b5b08284414a208257d70828c410bbf830d41626d641045a8e8a42fe6080b060585ccc156609b3068d82e6c1bd60d5b06898244dec8208ad04d18d0643d45f64184a78377d0301d641845f830d4162608ad0fa7bb605808221f325ea834ac1656172b0f9585ccc11660ab30b598296c10960a9b067585c6c10b623f3061e820f413460d350bf2a810318836aa520d085dfda883ed81045f65106199e0c3f065fbb6043dfd84418400826056081b841f42085dfbb08308010b40b2103d0830a1d045f6a107cf020b12e420c7a043e2eed8104ab6c10610020d814820c2adddb020d76d020c354cbd55c04185899540481020ddf25ea834ac2e56173305598296c19d6171b05c999d341079e781fdc085f4c13a63d49041e7ee06640a0b12ddc0c30d419aa0de318447ae061c3a170ed5c0c216d0301cb81866d8276c15b60ddb0fdd825ec7f2a380cd1c0d3534523e5eed2eaf9020599020cc359807b606115a6a5ed6c0ce0343f76087b063d82b6c3db60ddb066d859ec2ef609bb0fa391bcc2d5a9981860087b24f0921f511aa29b0b417521ef13e7864606151afc810b9687cb5f5018181851e82c4cd2aa32110689b5a04172609e304e9832f43f7a0aa2eb40c28f416260e630529832f417fa0aa2fd40d572d0501ba818b7982fcc2e6609b30f758296c18b6321134769135c122592818f3788b14718a2c84e140c26ec9b15828184089b77bf9035f5f20ef92dfd9c0217ed45809d1e3990308010b6482c4d810216a304d18c8443d061eeb06f582fad8e0217330559826cc2fa61e730fb58202c3d661fdd2c308be5418ba3b48e040c7d0dbe02c7011908b5c03be031eeb06f585ccc15661e730405834c41b9a22deeb80c2c4c9a9a29df110f87a8b8e030b1305c98ad4c14b60c830b999757c3ce665bae580c2d7410a58b01860882094a2fdb30184d18346c1636171b044d85ccc11660ab304d98242c19561e9b052d830ac3d56175b0fcd835cc119a4a6b040085b24186a0a3d148f82e0410420c210fe0838c41b221729380587ba413ba3599046e82f341bea093d073187d4c1a6a08552765896139c0379ff37ffbc005c4020a3d058987c4c10ba0cc31e82830f4eec21f6b047585ccc11660cab0f7587aac119a0cbd0bde82f33c4030b136c0087dac15d617330b5987bac14b61f1b190882e4cdc7e170f0608985fc701a7d4b3d1f85f1417de1f6f07119bb53b003177f4c00cc8443d060c8306f58ec049f95f001f000830f410ba7e750bbf780063ed617330f7594b7b0003085d06618233462296fff840085b2413626d7f3dff98dfc1aed7bff85ab822741aee32110f418320c3dd617330fb58346c187a085d118f85a8c2d86082527df5e7fe9a9a5d5f23a6830f4107a0c5d042e96dfcedfe6e3f3ae58227416ad76ff840085b24186a79bb2fbf826c412021f0136bf82d5cc2fe0d77355591c0413ca17e50b8d8226c186e1fd70559826ccccca17b306b985f143ec209d705c8834c2beff16c90b949fd346b320ae904d185ccc1b9a24b8adbfdcdfc1aee62eca5bfc36dc92fd737f861a83054d555637f861a830543d060c833cc05b5fe3d42329506bb830d4182a091d04a49aaac762a16f2a4bfd38fc97da6c7ea8bfdf52cc2ff0c01071e831d47f2a167b0f3d825ecf38a711d056d87b6c1bb60dfb04fd8276c144e22d50f7c82a843e060878b63fd41fcaf7e0811343f92ed48df60db3283485ecad0ff54bb38a985ea49075507fb67685fb4181e0c1127df85f143cdd4fbf8f378e314a7bd57bf912f9cbb4785234390f5085dfc135a0b1d0607820042d920c35051e9acfc56520d1b058d8226c2e6608b304d9829cc12160c4b0f758296c10960d73279f838d41a6a17e504f2960fc8a7e0db51c0687eec15b60cdb069d85a7cd2be0a9104c885a441462172905c085da42f8208210610900fc3dd20a4506ce8d66411ba6d05051196a0471294f3fa11f94fcaee7f1f87072382b6c10760cdb0413978fad67f753f1fca859ec12f60adb06ed837ec13b60a27116a82bbaea7f0aef06e2987ecba95453f863a8fe542cf6097b056d8376c1bf609db0513981941c3d5e3f840388b52dc7f7d850b87538fec7be) (ReplayFast.packedGroup 6 0xc3554c8a0d44123a0c1561a8989ad868293415da087cb52ea27c6b7fa882abd46a20ab305b585c6c12b6eb5165a88fe63fea316c90b9482abd46a20ab30b8d8256d96a23f9907248e064c39597518b79827cc17e617330559826cc3dd60a5b0b8db8d43d6a316c904e49d98396a30b330f5985ccc13660b9b05f5a0603c6a30c5b40c068d4619665124e1a8f614418698351fe28b7544135aaa90eea8e5544163aed8134006b5462d160d8b0b9985acc3dd60a5b55c065546186af1513135823142d8a67cb0f6b832bc135a524f044182e0cf42208aef8a8c5cb4115a0aaf061a85b14102a097f05db820fc177e529f045f8303c16fe17f50600bc9442f021ef14328ae9441a9a825128f1619469bea17b53a156e9461c7a0903108487df41afa62530bda9aa4be4a30c011c87879bd572217b51e99b2e044ab182518bda998fbf8a317ed050e82074176e083f742887cb568a2845104576d146186a16c50bc19e214bdda21993cdd61146186a0c314c28b61462d8a0aaecc28df1ace7e5e851861aa41442d8a67cb0457823dcea0a0caec828f56442e5a097f045f82efc18020c35071e85fd52b220aaf05bf8303c102a171955c885ed4cc7ecb811e9987d341206088d1084831043efa6252d5c8db6c50b22380d070a834542d3e0e1f256582bbd7b220d4d28f1899637b230e3d04818223442120d7d2b7885ac415621fd1192475646f8d670bacac8c2efc2fea0c0f1c87879bb0b231fbb063d82b6c1bb60cdb0b3db0a0353230c35060c822d4196a3a29694885fcc10160c0b0bf6820741bba17330559826cc1a360deb06ad88f15d0422fc9041fa9a44e61a0c0ed348c25dc3dae175704db8b5bc1badda91863c82edd8521ea91a9279b3b355231f2d56609493c82a5f291a0a9b0d053001d291861a822d4196abb411d1470a46186aa521046283314158a0cb5059a87cd50922172d0f96822b4107e08bf04bf82dfcab966ddec248c35fc107eeda10546ad9842fda73ed4f88a424416de176f4a90833db2123cf110f5a82ed43f6a171914d49401c161e5e64cf88c27bc1bde9521057b73c47dc22c5117688bf5841c7a17130f6e87e8c18c61793058782c559702380d0fdd821ec18f60adb0f6d8376c2cf6177b066382f1c13769981151294fb42eba0e4d0bb67b446180217d17eb082c3c162acb811c068310411b20a0d134a714463d92090f058ab2e04701a1fbb043d831ec15b61edb06ed859ec2e0e0d0704dd94fb5bc221fd10598954141751de118f648a494f4f1ee11bd08bd844121e0b0f43087d84618020b151ce8b2e0413f21ef9046c8fae30c230c01071e85c4c3dbad66173b0821d42d6a09b5048a82855ffc2a1e156f082b6c2d760dbb06fd87e1c118e0dc70f9882d44444aa3e10bf88dde418820ab90b6d8276c3fb61edb06ed820ec19f617a70493826f4181a0b4d680885bb4e4f1d0118b8982fa4bdca0aed042982b8c19d9ffe18fe885f4478ca0ab90f86adf8411b20a0d310b85be36fc30c01213c8310416a20cdb0b6d82b6c3db60b7b0fc385eec3d8e1fc705a682e2527c21e6d053682da327c317130f6e941eb47c3088d065c87a242df216a10f8285cec65aa0d44d6f0c30043d920cdb069d859ec2e0e0da7062082234197216a10f4482ea4544a1ebb04dd87b6c1bb60a3b05dd85dec2ff60c475a70ac38343c30c010f64838f42e261edd0bc08236412a20a0d173c8dde43e620ab90b5d87aec13760adb0f6d8376c19b60d3b0b3d823ec2e0e082706d3828ec2ef60d07066382f1c188e09bd587082614169a0dc3047e837c410a6175d0bb682ea42dda5ee4da70c30043d920c41307685fc4111a0cb906b482d34d3c216f9060682db4110a20f1069196beb61c30c010f6485c4c8f8a0c4130768223419720b4d0b509a7842df20c0d0f4487c1441e20ba90691b2c0416d1e761860087b248bf64a8118ca837ec15b60cdb069d94fb4842e521711328283415720c410be885a84544a1e8905d47f58618021ec913888210c104e0c2705138249c15b61edb06ed820ec187616bb0f8382a9c12f61fdb29f683935e2c27625065c87de582c1f161860087b242d6a08f9067ca798582c30c4104a882f043e620df11808679862e2617230be88d5947062093305916d987f0c2177eeb30c2c542e32b3a122fdb29844e22762504a68249c3ef2083b1ec09831b94c34a8118ca837ec17f60adb0f6d8336c1a761707051d94fb4149a084d5630823645821ac61860083104197217d10b508e0c43e622a251d2882c24128a2224fc30c7f7de0c20ccf17f087dac2e661eeb1908b8283e0c3080147d0a8e84130208770b3b8275c17ae09ad292798dfc16ae0b150b8c8227567418fa1840085b242d020e11058883804135a524f044187a0c114632110f7585ccc105616ab06fa87f353b41b3a19ce88a644632a3051160a68e8612be1f4f04d69493c1106ecc14ed0c2c749ee9eda1ec20a1105288286a1058a82454142ae6a15450bda853e4208bf0400828f41626ed8105c18326415321e990bbb87a3c1b1e720906b1aee0417260a5b072d8356c2e6608b304d98352c11960c0b289a7da87ad42eb8106df75a86143a091d0ffb79a86167e0ddf050ea12830d4382a10bf6bca842e461edd06df87dbc1c3ac2a10b877ca862e461edd050e824743fee0a6f6150c5c655b0182a1c250bb2843ebe0cdf4790ba283d943f4a105ff87ffd1e429f20fa50f9285894217cf76c0826fbc94309cf76c085afb8943fb217450612862f3e0b3f06ef9aa95e6424bd4f450fc2855143178f0f6fbb60418bdf0a1cf9087d3ddb02a0a17050c26b4a49da0a184418c8443dd617330fb5a600525019f218617836fc2e1ecf21b5da9c97b1e43095f7d90830bc167e0dbf0fb782fbce4be17196a907ec8610020a3d6e90879d412ea0ddf355285a35e6430d2b0b9587cac2e660ab30b598286c14b6085b3d6b8244bba43171904d6b34843e9eed80e690c253c19de0a6f2927b548611064764ca90d2bec162a517ed290f5504151a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1737051fba7442e5d9471dc38b34c412ce16d7055bbe1c61022bad0dc38c20fddf621e97040085b2412fe9fb1599887ac413620db10fdb859dc16aefc810572bd3452ea20d76cfd8c5b5dbfa1efb1844b82add17a1cfb1861a83064196a0d670bfb85ddc13ee0a0f0fbba4ac30f631f4f0fefa0743776354ed0546822b57b62e5b10f8c87d9c11ae084f072785b3c3f9e088f669885f841c3a1f76ded8c5c541c2e09370fc787e7c2ebe0adf0597b34c42fc20e1d06fb796c7956217e158d8ae6c415fe9eb0dcd8e7ac4193a0d970fdb82b3c16be0a3f6f588383b63630a1104b38239c122e0b1705cb8295c16ce0e1d669877ac61c3ad430cf58c28f41626f6a15558beac4174617a306c98315c14ee17ff068795d541c25fab1ec20a11050942a8a10fa7ba74355630cff4a2072ac62e5e1f0f04d7bb604175dd2b1855990bd325630c350bf483064116a1fdf42588357c1b6e3a290bf98202c2e660ab30b458346c1bd63f4904d196fd43d42ad30c258f42c43d620967049b87edc10ee16770b6b82d5c162a91814820742c6745217f304058302c2e660ab304d98346c1bd60d5b06afa074576624c415d688395c112e0d570b738c844104a6d4d1e149f21b76630b672d30aeb4336630d5f4998a0745666208976198ab4c36663bad16198a2f432663626b06ab827fd6ba1c3318608a74c5f062d1d104ffba7433a630d5768e882d9b5a631e975d68734c618020c35071e82314198a0ac50b62bf8c413320d9905cc8339c15ae0c4f0f6785a3c111e0a8f3d53a84c44e4a17e1679087ddb426316f90441b9b44145dfe31c418b70c55c621717042faeb435c631e975d6882cdc11be16df0597837dc3f5e08ef67908297d24621fb555e88277c1106acc1072f82c743ea20aad0bfa8f8832463abd104ef8220d5982773f072f82c74fea1dc318f50ae0c5a86216e705b38204487aac831044b750c7bfa2f83121ea87c8ce4be081145e87e0c61c1ee9d0dc18c2cbc1bee081121ea8297d90631f23392f620c62f12e7d1392fbb604110661414fe8aff44a75a17e16fe86ff4613bebad0efe8c7abd6ba19fd1860087e0410ae0e570b7382f9c13ce17e117129f1b3cfa30c012620baf443f020e57044b85b9c2e327c86f5e8fcf4557a3bad173688277b17a30abf46e87cf46110693d10f3fa374327a30b37042f8237c2dbe0a5f059787ebc162a171935408397d598209dec6e8fa7443fbeb5d1d2e89c97ddb021f8305d769746186ad8513135b6b44175e0dbf0ff0b2b43d3a3fed16d6887f7d03a2177f1edcb4746186a0c1525f6826b5e52255dec0e8fb6042efdfed1861a83314158a1f356d6887a852da2d6d10bf0820453e41d6d1e368b9b432da30811735079b46135aaa91754871b4617061f2321ea8f6e375a31e7f6d68f6a442cfe095f796885dfb95a3170f216598bb3e5a30d7f0fef87d3c2d2e0db76a6868b46147a171b05598262c3f360b7906bc8344c1226167d06018dd73e9a30c35060c82923a9a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8cf0f4b820fc1afe0c356878a4fc42d8a80f143d8afdc4197d93f1f2f8822b43e9e16970b3f8257c186a0db756f883064181dadf1dd6887a842efe1fdf6fb8953b5eee20c0ef2f8f3ec50f621f4f0618b47c4132e17b7061f832fc5fc20a0f7c38833ada56216aee8f8c5a5c2d920b135d6887a85cde2aef10f8a822542f3e612504fb6bbc78ce217ed7b508247410220bf73e35952ebcde316c90f64825fc167e0b770b87836fc3dbe09ff06bbaf9c4ecbe3bd57c3885b84183a088311e28336c13b60baf2948937543dd60deb056d8376c77d21733055982d1c12f60d4705b985bcc139616ab040582aac12b617296f3885da414fe0ba919249aba3a1e3bad10fa787f7c2efe1fe16a20603c6186a0cb579b86fdc7f0e216aeefb8c30d4102a0c155d68bb6049882bb30fbb8c5e0c1002091d51a8a5d4545a2ad510559825241c920d7905bc8256c1182092165a882e03e6e30c35046283314158a16c50f9a8233c12be1f4f0fef830043d92097f40b887e04142217110f888259c1cae16e705f38279d22e2d1713e43820442e326479669885cb4116216bb1f888b893a2e387b1044b645c63f6a7c8706abbb604112d8171dd6887a857761be71e698a6cc3bce316c9061a9c02c156a5a750fee8237419d249e104248215500021f70e338c5a5c2d920c356638831e42d8a9c71499887f2416ae1fe52eb385bcc13e617330559825ac3dd60ceb0b8d8fd24a9959c71858b85cdc147e8dd0e638e51c4162e) (ReplayFast.packedGroup 0 0x1abe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 145, 193, 206, 213, 215, 248] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h128, h145, h193, h206, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R2.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b72 b96 b103 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b56


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof)
