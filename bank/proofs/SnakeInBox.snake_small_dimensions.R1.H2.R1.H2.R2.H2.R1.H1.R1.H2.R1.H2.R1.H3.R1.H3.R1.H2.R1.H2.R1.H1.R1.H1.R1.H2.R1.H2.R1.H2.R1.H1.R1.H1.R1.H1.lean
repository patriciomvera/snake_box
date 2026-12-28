import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
  (∀ z ∈ ([(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
  (∀ z ∈ ([(31,false,true),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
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

end Packed33Bank.R2


namespace Packed33Bank.R3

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
  (∀ z ∈ ([(3,true,true),(31,false,true),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,true,false),(31,false,true),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3



namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 40134926016521)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 4 ||| neg 8 ||| neg 20 ||| neg 36 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 36) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 36)) (b4 : f 4 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b36 : f 36 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 41, 73] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 20 ||| neg 36).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 73).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h41, h73]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R3.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b36


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304007577765)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 127008023060679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172850320)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426915254343)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164759))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890896033) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 61030211084387)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))))) (.fork (.fork (.fork (.fork (leaf 4555197) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 16643981331) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 11543273516)))) (.fork (.fork (leaf 112161729380396) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 13690830907) (leaf 14227767355)))) (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 15033172035) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 123158993305676) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc890f484cf261002211106c04f72610021f15044a8230c12220dc310c082bd2439316b906824fb2619b609db056d8376c2cce099715a04cb266be21fd29164c5f2c12313cc98ba987f4c3c260d5b1c64c782c3f3528c99f4085a2a6193178d10448229c4d022ac09ba4c7c2c133527499e388266a7693173515a4cd0c4178533498fe887c22469317530fa18ac8451221fd292a4c78ac3c362b210f6c4c52614160c9a90a4c200416820941047888ac43d213a49851e820f418a636b105e14f12610020bf10ba988dc450e217350f248358414d6166b0f35825ac14161e0b068582c2c13560a8b04c582eac2d360a4b0b2d87a441b860bc304788214c191208730b2085b843d320ae506a2857e411b20ca49444c5b6c3db61eba9044cad442f1a0ddb05534dc2614160dca9384c2cc42e621e129584c20041baa092104ae87dc43c36250985058212a72130b5106a885e8a62130a21056c484263e120d151ba8831ea6c1317b50f3a498263e120c410b3d8376c13b522098f05859aa78133601068a4b02618aa09349a04c93c43c552409907887dc270131fd30b71825ca601309490572480261b021e3105844bfc6137a08529bf8c5d4c4be21ec304de8250c47e308530fe98216c6be30a0b04ad497c62ea60c9b0b4d8282c1a16095b052d87f4c2dc608529d78c214c55e308730fe94cbc618a61fdd04ae4f3c61a16169b14784d3c614161e2a9278c282c193628f18461877d41b8520f185f885f241b920b089bb8c5ccc3fa527718b9187f4a76e30d0b068d4adc6113a0cbd153848dc6105217f50fb885cd44ae30a4b0585825aa52e30c3f0f5b82ffc105e1e5f0aff8283c7f620d6e9538c5af42f65327184cd85a4478e31f0b05c54b1c61002090b0be58ca841b0128718bfa8aac4796217349fd8c5fd477612fb18bfa8dec62ffa3bb093d8c335416693bb19c1088484464223b18b4582e2c14161f0b0f0d8256c1336381098d8c262c48620b349f58c25745d630a0b0f0d4dac640620a5a9358c7c8c18a53ab186858312a556308290bfa85a4245632cb106254f2c63cd62cb186858262a696330b1062d492c61416085a9c58c216c51630a0b05554c2c63c1616ea9058c7d4c2d8639109798c7e0c2f653731868589cc62f961e189d98c376c2f752b31844e829f418fa0af29e98c82043be21eb90bbc828c272631f53063d825ec15b6083b0b238599c172e0d150f8e85c741ada34d09e18c370c58630b351a18c5a6c48630d0b0f354e0c612320bc30be5880c61a16169a9fe8c9a043e112fd18bf887d4c2cf6094704b38265c56a21f090b8e85b243fda0d1505d9834ca63a30cc1052c48746128e0d149f68c2cd45da31e191b68c35ac3e16082a9d68c282c18561e2b068c87b6279a30da506994b34619e60d149a68c33cc1a6524d18bf887d4c3fda16c90699834542d2e3751856d8591a4ea30ddb04b34ed463fda0d3295a8c259c132e36010f8e4f546113a08e7044b82f7472a30953053e82d4a62a3080b0600822743e3a16670f338259c15b61edb06ed85d9c194e089705a98254c14fa0bdd054a826543d192f91840687c726f23080105f8836041612162105e485a427b230dc506594b64610020bf104b083584192129918ba98ce0476420bc29f48c8a84184d2e918ba987f4c12b60a0b0f8d8360a65230c8b05458282c3c16095b054d8ce0443412891868d8342c16b520918bf887d4c18f60cfb0b4b8bf8276230c250b68825b43f120b1d115082dea6a2316971288c2b6c2ccd391185598310a52231f170f6d8329a4223175306058a844424136118ba98792c70422a1185058240c1a062b009e08c22741a7a08bd05a949046114a0ad89c08cce04494128118bf887d4c16da0d6d17f0c7c241a6627e186d882e943d912be184008d00417e123e185f885d4c2d161e8b04c582e2c14161e0b068587c2c18161e4b0615878ac16d61f6b050d8786c12b6174b0b158206c113617cb04cd8ce046d4221a10b2e8374c3fee169d06698ce8416121fc9040087ffc4f420d8104708e9843f9a1ded05da8f60274c337a111308259461812261840087ffc18da0d830544835045c022fa106e187d642c312fa18bb2824626f4308c304e149e86182208c30b6a8aa8267431f250b088230c13860dc30f6c85d941a320c99048c4868611863f209f50c3494150a1df89b50c2004190208b712504aa86176a0af49950c23a43c3122a18f6d8799a79431edb05434b28615b60cdb0620492862ea63f2106818ac8477021fd29f90c5d4c13860dc304818ec8613e61fd29590c5d4c1a0625c09190c200417e22c2106c0830442d2234c10fe482c224243175306058242c2e160a0b068587c2c19360b5b058d8cf0258430bf11c608d304161138218ba98792c1a960b4b05058342c3e160c9b068d85d6c678333810fe9827cc77020dc312e0c2d0c12b939c18f358342c1316169b13608c3025d830bf10fcf82c224d830ce51d60c24442d212ac18bf8828a43c521f089e60c2fc4648217529a60c2f242c2216909c60c7f2411c21e909860c230c1b8520c186dd85eec15b60ddb0b4b8259c568336010b8e4cd0614c60bdc91a0c200417e217531120836041822169105e487f2419ca0bc306e18780c1686095d1920c2f4c16112241840082fc412c20d61059b822dc1522095d067282d0c1b852f8185f885d4c12121fd29dc0c27cc2d060bc299c0c7bcc3e860dc29ec0c230c122216f49ac0c782c11d525818af8877c42f62318184e88310243030c9b1f40c282c3ed52e818fca85cd26d031e0b054d49a0615b60c7a9d40c257455030d81058d87c2c2e153c8184c487c7259030adb06ed8336c2f762881862085ec42be1208186008276c2f760c4105d8857c276030adb066d4ac06193609c29980c2e1417fa09189e80c7b14110a0ae49a80c300413b617bb0af8877c417623e018f68831025c030d3904cc4d80660021f529300c300413b608870b43831043d721ed105bc4d0061b020b0904858342c1a95300185f987fcc1a65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb0b038251c12ce17e704cb8255c1a2a1f390f8c8bd546daa27d5058e8965418820cdb0b6d82b6c3db617170f5d8261c12a60d530631879f46a720d3293eac30042fe21f530b6182db41712176d0b0e834cc10862b3106ac8354c3cd22ca10b8b4db56180217f1044e85b0c17ba2f95057382db41712176d041d8210c3fb60d590f34831025eab0b130f898e0e45f293b5586008227419520aa90f548bc941bb60947068a87ce43d1e2a550b8b8b95615b61e8714cc8224c12092a558fa98265c40aa0b130449834cc53320c63056d8321c2ef1205586a982bf477612f958600822746cca0bdd06ed82b9c2ef6083b0fed8d6561882259585e887b843f1129958600822743ea616c31d528d9941bb608bb0bbd87fec160e170704a38249c12ce099704ab85c641a2a08b9137282f742ece1f67057382b6c3db6083b061d8321c2e2e09870fed8310414820bd1120a87e2413c21ec1047c8318c1a660b1306a982bf457c924158bf882e242c3a38390fe082c4c15e6095306ec859e412092be5860087d4c3f120b1d199287b042ed208f906318798c1a660bed183c4bb96141636e58b4587a424dcb0c010f89877a462ca1717064b82b6c2fb60cdb0b5d87a1c164e16a706e3831042e0a0bd106388f5944aca1ffd0f5a4f59612da161d1ab2c58342d9925658b618e5963f1209e104064c596113a0d53063e87c4449f136658600822743ea616c304ed858ec13760d870b938269c11ce08971ea88310417ba0c630f3182f443e26160d06a9879f43ffa09050b82859e418e21fc10b668278417da080d06998f0a43c4d3aa5860082274155216a90f5482b74129e0b6d0bfe8eec43d1e332506ed8bc9613760d870f028241411260c709992c7d4c2d8608bb05838259c182e1f11058e858e411e60ac29f12c30042fe2089d1a1282aa43d5230991fac87e342ce23d989a12c3004113a2585058a82a542d2a1e950feb85ddc149e0c9f06ef87f7c2eba0cdd0b9c8b6142fea29c49ce2ca06456a129c5916282d7c16da2b510f8e8376c3cce08970f6d8e114683122c598628225c1bb60947068a8e3163e7237b106d74c3163ea617fd15c282b6c2d7615fb0f4385a5c708a0d3305898354c548a16b504e38376c128e0967068a85c743e720bed0ff48f162548b16c306018eec413ce0daf06ed87ce443a138458b618318c2eda0b5315a88376c138e09e70b5a8300a570b1647068a87ce46b093d858afe825725b0b28e9100c4d61677620dae92c2c30042fe21f531c9c820cc16263cb905b682e2412da098917828598c12a62a990f8b82b6c3db60cdb05438821618823f0584b4823e25e0b0c01044e87d4c2d862ab906ed822ec3ff61607058385c1c128e09670bf3834542e3a08430f1c82fb411e61f111c7c8cfe43be20dbb05dd821ec15b61edb041d8336c3d0e0a3b0fa382a5c1882215904a94cfe61802089d1e7c87ce43e320d590f348310419b616db056d87b6c2e2e1ebb04c38354c18e21e7d0b824f3e62d861719045c893e63bd216389c7cc3004113a0bdd0bb387d9c15ce0adb0f6d820ec1b7617170f5d8261c3fb61df106a98310418e20afd052085c142ed2170f0b4f8c1e274f3080105f88302c11161e4b06c082c243c6217d5068882c8260f3080105f8823dc186e1e4f06af878fc2c7e082906c2830b43c320dcb0fe58282c16160c0b0f258292c1b020b090f1887dc27573311905e14aae6113a08e719ac82f727973089d15a887c741bb6166704dd8361c11ce08971a8082b6c12a60d530b2b8598c17ba1e7d15988d4e62e0a0bed06384e4e63ea62dd91c1c8ad443e3a22d906ed8599c3cce1663044b82b6c3db63c110b4b87e5c4f913839844e87d4c2eda0d330b4b8265c15b60ddb064385c5c11ce0bdd0b318b1625bb317f1044e87d4c1aba1f13116c82db41712176d04b6826241a66335906ed8265a45b31f5315a887c741bb616671ea882b6c18c620d98b4b834ca7eb31e0f0568877c47d323ca105dd4ad6615b6174699acc3004113a09db0b1d8361c118e08971ea88310442b30d530f3e87ff4120a0b550b3c87f0254b309bb06c3831c41a093c59863885c1258b30c010bf8822743ea6176d04c4823e412d21f3d06208794c13b60b1306ed8265c1a653d9994cc82b6c190e16671e408fa62533316bb0f43831c43c093e9986008227419521ea905bc4ea662e7a1fc0954cc5fc4113a0c870b3385c5c3e3a0b5304c487cf411f13099860085fc4113a0ca9055487aa42e9e0893048287a1c1b0e0adb06ed8321c56a2098905bc4c4662ea61ef31d904f866141608da970cc254c140a1f78930cc33541a620b3512b887dc244330b0b05254f0662daa0d80960cc23cc143934198b618309c17ce3c68940cc376c138d301985f6834ca403317f106d68bba466d216c306dd85eec3f76087b106082b6c1bb617db041d85a5c56a215e7054b8e3a25dd316c3063d825ec15b6083b0b3387b9c2e2e0b970b8e87c7471d30c0318b44a3a62fe209ad0b5a87b1c1b8e0adb0bed831ec3f7633698ef8857c415a23fa896b4c2ed411e935698efa833544cd20dc294b4c2ed419e931698fa982d4c1aa616b31b34c5dcc1a652669864d8282c16d61f6b1550489a614b608529e34c310c3ce92c69860085b6c150e0c410f6085b0416f120698bb6834ca7f5309b10f844bea610020bf1064d82a6c14161e0b0615878ac2e361ed9049e82d843d060d1898d4c2fc43f920bc905844baa61b760adb0f4349aa6418215f09d54c20042ea61e2b0f0d8257456421703188487b627153175304818340c3d8520a985da827d27e530c69048c4bca61a1617ca9b94c20043ee208f11384894a26653096d0f8448ca658620bc29e94c7d843d212d2985058d4a61b961e189294ce4241b0139298f8e8d4441a6531298b8e884a62fda1f089f14c5fc43ea616a50f528e8a63e120d3304bd820ec172d3c29856d85a5a585309830fe94d0a618420d809214c321c150e0adb0f6d831ec2d2e1e4715608f0224f9317b306994ef2611e2) (ReplayFast.packedGroup 6 0x2363850582b846dc92d63864485b826ac70d2106c04958e11e222190fe54a58e2c5a092d045f4858e113a1ead0f8e85c7462d23a638ffe8200c17b9326386d687b443be13c638bd48257258c70c0b1d548360248c71e4b06a58282c1a160dcb04858be8e3c32080106748ca8412ba3f2906c048e8e3dfa3d849ed1c2c6c12b92da38ba98786c1a360a0b06858326c16b6338116148a6426d470ba906c049a8e2f2a17349d51c950c62321735059a82f0c107a35429a51c212c5d6225429c51cc28c14220d809851c20043ffe09410b20829b43e1927238fee82f0a7647099f171187a7a66470b37051b858dc5b22168b04c58282c1a161e1b0f358950c46852e23840085cd4166a23430bca827545501222385f88302c3c961e1b04ad82c24623225c304c582e2c40860d0b0f858ef0e3cd6099b19e1c5cd4166a0dc316e1c20f41b7a095c92e1c200417e22ab10f48820443c920d8104a0859042e6a257106b84cb0e2f2a0d809161c5ff47987361110888270c4e9223209c61c282c16161e1b04b588d0a7e873bb11afe8950a6e8716910f488d30418220ce115f048d0e2e6a0b3505ca8d50e3daa095c92a1c27f42dfa095c94a1c204416113143840085ca43e520b4f066a8230c12220b350b6c8d3c414d53c438b1b8b64419aa31b09221c33dc146e3bb10bd74c10e11861eae9021c5a2c17160a0b0f858256c13363ab895c1c318c2f6533838bda835d247073e250afa82ce41802089d1a7682c542d2a099506ee87f5c2eee0a4f064f8377c3fbe17810bae833746b3a0b0f11de8e9f41a2a2ced1b814fc0e623235f105354dc0e7c060893066f82fc41b0a162d0bfe820a419aa2619059a82c2414d60a0b0f254f80e4dfa0d530b8b8225c15b60ddb0bfd85c1c2e320d850bfe82fc42d8608b904148cc942ed21e1906e585f2c14160d0b0f258262c7bfb0b0916fec78442d2135fd8f0d8346c16360a0b068587c2c2d160d4b0b8588c824dfb0afd0fa985b0c1b0a3bbd060187b9c13ce15e7056d8376c2fb6169704b38325c163a095306318798c1a661f5f05f6824b419be16bb0f43831c42e0a17690f0c820ac3e160d6b13d84e9f62d86164704a382d1c15b60ddb041d8219c13ce089705b38b3b4163a2bbd06a98300c777b1ff505af4aef616260893050e48ef63ea60899115e82c4c112638c5068a8591c168e0adb041d8219c2d2e0b67155ec34cc657b176d10ba48af62fe2243d05b682e242eda161d109e85b0c1a2a16470f238251c15b61edb06ed85a9c140e0be7044b85b3410860953152c859e416b1213d8f9c8d0f41aa61717056d85aec2bf61e870b5387fa42d9a3c589a1ec2bf47f39243d8fa98a3742e2e1f17044b82b6c3db60ddb0b5d857ec3d0e1697054387e5c128e0967068a82c743e720daf0ff483614105217050b18831c417da0d3304888afb42d22165104c58eac412e128dd84a98354c18c60afd0fa9836147f3a0d150b238791c128e0b47056d87b6c1bb6083b0b5d87a1c2d2e0b7b05b3834cc163a0bed06388a964105217050f3c85da43f121e190fb08c1762f962cb10f484fe7617e21f3906d78d84416120b110f928d30411863ad10b454d67617e21f530b6182b443be20dbb05dd85eec3f76087b056d87b6c1bb617db041d857ec2ff61e870b4b82cec16f60a07054382f9c3f2e09470af382a5c1a2a2ded0f9c836bc3e321fe915f6834cc1626095306a9824142e0a0afd0601859e42c621fb11b0887fd419be0b0918d48210c16221f2504f68356416921f61170687d2a57db0c630bb685ecc18b208f896f6c7d4c2d8626ed0589834cc18c6176d0bd987e2414ea0a429376c5b0c1aa62ced0fc485f843fea0c029676c2db416bd34ed8bf8822743ea616c31f3a894b416da0b890bb6825b41312161d13968fdd455720ddb0ffd8581c2e0e0947049385f9c132e0957068a8210c1a660af31e568beb43be20dbb043d82b6c10761767054b881b617ba3fad95988354a5f5b089d0b61822e419860dd9040682f742ece1f67067382b6c3db617db0b8b87aec130e1ea70f938354c2e0a160d045a85b3418e13cad8600822743e721f1913ea8356417ba1e6905738310410761fda9396c3004113a0aa90f548fd647d321671172a8321a4a5b0c01044e89f341a520aa90b5487aa411ae17b706278593c139e1fcf056e8fd642ce22f2506ed85c1c128e0d151daa85b0c664a08b893e6c3004113a1f5311a685c5c3e2e08971e5a82b6c3db60ddb066d85cec2ff609070bb385a5c16f60a870b838251c12ce0c4105ee83454163a0bd10fc487b0411f20c630699823cc3e223cf895a6c20341bb6092691a6c3004113a1f531eba8318c3cc63f7506a982bf467ea0ddb0bbd8249c12ce0997058e834cc17da260d05ee85d9c3ece0ae7056d87b6c10760dbb0f5d8261c158e1fdb0b1a8310414820bd11dfa87e243be21ff5065a87d8418e217050bb48793c2d3e228c9546c2f2c3c16162a9146ce23460f20d0e9646c7864691b1fd31246cd7c41b95388d8ba988c34521a0903068182cdc3bee1f0f0bdf8270c62923a789186c22dc3fee088f043f8e9e410522ee49486c23dc186e20b50b874f83662921e4a9706c2a441416168a9306c3004113a1ffd0f3e8efd418820cdb0b6d82b6c3db60dbb0f5d8261c120a17050f3c877c418e13bf58b6182f4472c933f58600822743ea609db04dd8361c2e4e09a704738d4041882160d05ee82f443ffa1e7d0b3e85c1418e216cd05f6834cc2d2e0adb06bd8789c4ac93f75844e87d4c16261f131dbac34cc17ba099706ed8239a7aeb3d5104a98376c1626089305338259c42eb0a1d058e4f9d6113a0d5d0fae8598c78ea095305898e0e45f693c75860085c5c3e2e0adb0f6d8336c150e0c4105e88fc125f6b0c01044e87d4c16a63c110f9e8bad418820bd1047c8321c2d0e0adb06ed85a5c10ae27c8975ac7d4c19b609db056d8376c2f2e099713e44f2d6180217170f8b82b6c3db60cdb05bd8d652416b0c01044e87d4c532a3b551b328376c2ef6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a514658345443760b4f0bf682c743cda0d330f1287ecc11321fd304ad8282c19362e9105e1486ee2ea61f8d115d82e3c1a0a322b057187ecc47e122bb8ba985f8c7c96085b050582aac12b6203305fc482ee180217f10b188b36c40361f09063d859ec15b60ddb06dd8276c3be2315b06204a4ee180217f1121d858c459b6201b0f84831ec2cf60adb06ed836ec13b63e010ef8490ee2fe21f530af8836ec2f760adb06ed831ec2d2e09470f8482124134a0d150be282094151e0d330fd98e06c4dd60bc29f6dc7cb4155a0b4f16b58353a75b7165105688263c130a205a9e6dc334418812cdb85d888d6a69b70c010fa987cb466160c410668877c459160dbb106085db415b60bed106c48d6e171e17b105428e56c169d255b8be28345272b7163105d88dfaa62b7165104e88816c1a9d2e5b84518a66c6f360c529d2dc5d4c19aa09350535879ac14160d0b04ad85a6c3fa6305b8ba18370a40b716a31fcdc314c10f2379b862d89e6e3c161f2a9dcdc300413420aa1051c48e6e1a1608b305d582b926b37168f05fa8ba6a73370a0b0b954a66e130a08a30f6285ee27d372a9b0fe94ba6e6182169b068585f2c46352a9b8fa189042653717530b0882f2419b21e2b04958282c3c160c8b0b458326c1ab60a9105e18ce043fa609830b7048c6e170a0a189e8dc5d4c3c960b4b050587c2c1936175b05e18ce0415061fd304c182a3c3c9e0be104ac4886e180215f10ef887ac47c01241b8b648cfaa70370cc50be28fdac151d201b86d8826c4169e37eb85c78f92c2fc638b10ffc4cfae2fe21f530fa482e942be20dbb0bdd82b6c1bb6169704b38bbae1a6636eb8f3682c724dd70bf10ba98260c3fa6095b0bad8282c3e160a2b05a582c2415c209c504cc4fdae17e20c9b054d8282c3c161e4b0b1582c2415c22e0096b5c95ac170a27aa92b5c5d4c1b860b851d358314c10a61f2304398b2324cd72d2904ad4e9ae2cb60b0b0fe58286244d717530be982cdc3bee38a9055f85a6c43560d0b0bca879ac2e6937ab8f4f8910a4f57169b12558342c3dc6226891d5c26f412b93dab84008216c14b6165b05058342c16162bca90d5c20041936169b04cd8282c1a161f0b06058792c3cd60b8b16e54d2ae3e7a0bdc9255c5d4c1936169b05058342c12b60a5b135887f4a4e573a2b04ad4ecae144216909595c5a6c1a161e6b17114f4ae635216909695c33545b15352b8620894ae3d6217110f644a4ae6c96085306298378c1946362b84ae898ae3c363a2b8505829ac5c45322b844e826c41a0a1e050fbe85a4a4857085b052d8596c14160d0b05858786c12b6169b04b58ea8a57970c0b0f258262c12d62dcb86c08c6a44b970b350b1085a42539717530fe18208c2d3a1e6f05c985fd410b60a5b05058342c18161e4b0f0d8262c2d3623409465c200417e20b29045482edc3f1e098f06a7826142d460c53042d8316c14161e0b0f2587cac16121751043c4f92e150a17e304294d92e10b638c30b2d4e92e78222a4b86718f54264971e2d12214892e2fe22fd106ed85eec2be208c90fa485c741a2a3f8b85b3820ec168d378b8fa4834524f170b850b4282fba5717089d06da8962c1a7a0bdc96c5c24d479e21e6a92c5c22742d6a167d06da4c62e2fe20cdb04ed82b6c1bb60dbb0b33859ec3be22d130f8e4f22e157a08429645c77c476622b509245c7d4c18f60a7b056d87b6c2c8e16670523834542e3a0cf30bd24cc2e2fe21f5304ed8fb241bb60bed0b3d8265c56a220690f844f82e10a6085b0505834ac15560cb905fc4c82e2ea61fc3041182ffc163e15f305fe82e141a4a1f690bc98e2c4492537f38efe8eec24fe720130efc4efce180217f1044e87d4c2d860dad10498310464c61ed11e71836ec177617bb043d8830415b61edb06ed820ec2e760c7b0bfd8241c3e0e17670b4b82a1c2e0e0947054b87c242e321eb918b487de41a2a176d0b31822e41a660bdd0479879f43e2216389739c7ae416f1367386dd85eec10f60adb06ed820ec2ece169704b382a5c42c53873840085ff46b263ab30f4885a4415c221b305058372c3c320ae906c088b4c2c16093105928782c2d5617f890d9c200417e20c0b0f2589ace52860d809d59c20042d16098b05058342c181617cb1971492ce4a863bb09c59c200418161e1b06c088e8c18222c71165885a427667168b04c58282c1a161e1b0be588e8c6b263a130f0c4a4ce2d16098b05c58282c1a161f0b0f0d8256c2f96099b188c8f0ce4746091910218370c70671e19061e82ef412b920338b9287f4a7fa71ec704e38371c15b60ddb0bed85d9c2d2e0967064b8858a6ba709310592877e273a717fd069a4a74e1b0231d3850885a4243a71e4b06a58282c1a160dcb068d88e8c123132d384c18366245a7080106c08af8446c60c0a9269c200417e238c10644836041662097097a9c7a4415c2374293a9c2d6c62313b5395788370a56a7095d041e834d246a70bbd06e14f54e7526080096a9c302c1216170b05058342c3e160dcb064d82d6c16360919188c8a94e12ba0c3d05e14894e10021753042e8240c1a0609c3064d85a6c13360a0b068587c2c181617cb05c58ce4e1b022393848c879043d212d9386818270a6b270ba906708c17412312993844e87f6c6a26083b040187ff415ce0bdc9d49c5c543e2a32938bfe85fd45da20d349649c21cc2ff1349393098924e2ea60823051182fe261270d6905bc4824e1b5a3f138bf88336c13b60adb06ed836ec2cf62b510ef88b44e13121f089a89c336c13b63ec9056d8376c2e2e099718b48ad426c270b6d06af4984e5a520aaa9d09c200415d216e906c08302c2e160a0b0f858372c163623a315714804e155616ab05058782c1b96091b11d18786267c70c0b04858282c1a16084b06a58902273c71e191b84834ac15560cb90efc4bb8e3e120bed103449b8e3ce217f89d71cb18c10012ae39e318246265c70d8105748786279c717f115a887c741bb616670f338221c15b61edb0f5c831ec16f62c690f8482f443f11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89d0fa98220c190608389157c30042fe216c313fb8374413a23fcf157b87c2418f60a7b0b3d82b6c3db60ddb06dd8789c2cce0c6704ed857c4629e0da50552898bc188217b1050e8fc3a4c5f080106178363c2f1e15f304c28e51c12321e190fd485ba415d22d5306c04ff3e180217f1044e8c93c3e120c7b053d859ec3cf6097b056d87b6c1bb617db041d836ec2c8e1e270b3387cec1a0e09db040382e5c2be20d1518a78fd3c155216a90fc087c442fb13f4f8600822743ea616c306208ee6c13420aa1044185f642e320a250699823cc7e1d314f86008a5c43d1e15f31040831042d5e17b118c74c93e431e29710f47857cc60ae0ddb04938259c4b1e15f106dd82b6c3e0e1e87048b85ae46b1e1fed0bf68c8ac531d358f8b618fc3a4b1f09b106d88a63e2d5e318f900787eba431f089d0fa985b0c7a1e305706ed87fec160e092704b38305c611e088306418d05c7e1d308f8b618bc3c7e1f38f7058e4bc3e2fe2089d0b6187fb4159232870b8c8941a7a1f0c010bf882274155216a90617857cc481e15f11ffb836ec2f76166d056d8376c120e09670bec82b241639240f84d8836c42f1e174f1007c90ac7c953ff78b61857c4569a17ba93fbc5fc43be20dbb05dd85eec15b61edb06ed831ec120e0b270b4b8329c128e092704b387c2459ee2af78bf885b2467d609a50b374b3de2d860d15147b8e3de2cda080c947bc22743ea60b1d0ff685fb43c1a0d8d0f59834cc66ef088306418d05a7aef0c010bf8822743ea616c30b84825b42da21df106dd82eec2f761fbb056d87b6c1bb617db066d878ec2e7609070f8387a1c188e0b270bb385b9c2d2e0b7b0f7d82a1c3e8e0ca70b0b8251c124e09670af382c743e3a33371a9b87b7411060c8305ae830cc2cde080d145b8d2de18721fd90b5087c42516f16e5055287e244aca1eb905f0821d42f1a30930fb14ccde113a1f530b118248c1b1935378fa985b0c43ae1e0d05a682fb41a9a174d107d895941a661f89068a82034166608750bc68258c16c637d706178363c2be60b8510d34df5e1802089d0b618310417ba16b905018e75c2f4a17e905824e75e17d217a105ec833f243af0c01044e83634131a16bd1e6b87e24138208750baa4f35e3ea61eb30fe287d8a49af0dc31c6bc5d4c2e860d430fe98ee0412b92f578b74825726eaf17f1182b87c2418f6097b056d820ec2cce0b970f8e85c7459ce1f5298abc27e415c921578b368355413192e578bd8828726caf089d1dcb87d4a74af17f10b8b8ce5c7fa12257844e87d4c16a60953053e8788c2ee60992982bc300413b617bb0af8877c43d6231809dcbc588c3c46095299cbc5fc4112e0a9706ed820ec12ce087b0b8e823242be12197860085fc4113a1f5317e88376c157617bb05fd8785c112e3a4b0af8877c43d6208c904d885d241462171d06e08599c3cce0adb0f6d85fec120e16970503834cc3cb21f19130b8f85e12a60d53059e8338a4c2f1f53048982dcc10320a38910bc200419020a8119914d05e2fe216ed0bf682b243f7e0c39066a859bc496608c304888246c6b021ef491f3c264c12a53de78bf88301c140e0adb0f6d831ec17761e470f848bb9e6f1615f09b73cf2043be126e78bf885a2417121df10f8e8f39e4ea217ba9673c79b42d1a0d330bb98254a51cf0cd51ab34c39e17e21753049a829ac14161e4b04f58256c16121fd306588204c3c9935679d2d8fc0c1269396798a48256a52cf08010af982f0c19360a9b0b4d8282c3c160d0b06158786c2c561e6b052d8d69c18a608530b1e8de9c2e2a1f15049a4de9e12ba27a78bde88ca2774f095b15d3c282c14d60b3491d3cb89c1b853da78af9892ac178535a7840082fc43f320d9904b082c62434f2d271f934fa9e76e2095c9753c22743cfa08189353c5c64120e1fe712834ca9e3db616da9153c338c12a53ca78fa98369416e617730fec85c744a2209069053c931c136d3f27950385d4c12b63dc70fe98296c2e860d0b1a834f49e2c4a23869693c5d4c5c4e0aa306298216c624f0a0b04ad8f89e2e861fd29713c5d4c484e1fd304ad82d6c14160d0b042d8346c475608529213c5d4c1286087304ae8eb1c10a53fc78434824625f8f1fa906c04df1e2ea61e2b04ad87f4c3e8608a50f6c4f71e2ea61e1b04ad8951a4b8f080105f8836442f221fb890e3c314c6f361fb89763c5d9c15b61ee69363c261410a53ac792588786a558f0bf10ba982d1415713cc785f883124601134c792b182462498f080105f88364417220b709063c282c1b96330097a3c5c743e3a17ed17714ed1e2ea61e1b04ad8e11a468f080105f8836442f220bb892a3ca11c3fa539478ba98372c3f960a0b05858256c2cb60c5316238214a548f0b39050c4c91e3ea616970b2b8d01a588f08a3187d4d11e661617ed1f644e11e4ee2095c9423c314c10a60aa30b71825725f0f0a0b0f058da1c3e5616c50f2882ee2470f176d0bd94f61e1bb6348696c3c5d4c1936085b06298214c164608730bd982a0c3d85368785f88792c155635d305844ca1e3ea6094704cb8801c1a29348784438361c2d7209049443c34cc174a0d149043cff442c8d3f078ba98792c16960a0b0f858326c10b6175b1d788370a5a0f37fb0ba94d41e2d360dc29283c30e42fb20b7d05614c41e1a921e7313754f81e10e60dc29703c5d4c3c56095b1f4d4e81e12b62a0798a48370a640f0a7d05ee4881e7336095a9e03c282c2d1616909a03c2bcc1a6524078f7187f4a700f0b3905fa8c7ea600f0dc519694801e144a0d329ffdcd66c7db63b7a9bfdc326c10b60bc30b998314a67f7099711fdc81a456a13dfb85f8824942dca329b1e8d82c2253f71789068a4c7ee143221fb8ba98372c2f961fcb05058342c1616095b0b4d8596c1b8634fb85e18314c10a608731bb84c3ee13c61fd2907dc5fc43ea617890b1289dee60320b1c9dbdc5fc42ea61f5305c28a4ec131e2e5b105d857c41b760bbb0bdd82b6c3db60ddb063d87c1c3d0e09170b4b85e1c128e09670f8485ae41092) (ReplayFast.packedGroup 6 0x80926b05e386793e0852ac70de2842ea568e186f187b8ca98170e18b749aa82a1c317b10620583863be22b5104c48bf42bec327510b8e5bd86113a08e7044b95d8617ba676186a982cf412a57b6185ee96d8615b61766b5b0c59b414aa1f1d0b338799c15b61edb05e38309c6c114d61a6508283c1016770104ae8786c12360d1b05058782c1a160c8b0b458212c2e561fab053582bac193615eb05ad82f0c1b865ea13ad0936842ea6786105b285d0c3fa6098328d085b8418aa09350bba82a42f0c317530fa9823dc2e861fd30599822cc2e6651a10fdc833dc18aa0a770b36824d41ba21df106dd85eec15b60ddb0b4b8259c19aa0d33058e82fb42ded4da1bf50826daeb4317530b96832b42dee0cf728d087f4c10e616730526546862ea61f330b9983432fd430d850bb857a863e0a16450bb8826daed431e6306e88254c3be20a97041d821ead5430c05043287fe2e5430bcd0af898a862d4e42a1856d836eaf943082906b8572864ea20b1cb650c2b5416694ca18ba99a28495820b85219091002f14354c104699e002d1430bc3064d8282c3c36095d05c29ac82fe43175335909530411a678011d248f27c18a61fdd1da456c863cda17b2b590c5d4c193a440104699f884864317330f998314c18b60a5b0b2d8782c1a160b0b043585bac2d36096b06868370c18aa0dbd049a5f88617863da7054d85a6c3c160d0b0435879ac14b608530bde8b022944373c106eb8217c12be15f305c293084193a5820a610c5d4ca98208d33c0092c043fba46c0ac10c5d4c170a440116838282c3c9647c10b998314c2cb60b0b04b58c6a440fe3e9ea3e0c2f0c2d360d0b052d89e9c10a573c1840097304166e16010f5b857ccf5820c9d276082f0c1536169b0f058342c10d61e6b052d82e1488020853062985ef43e462c08a760c5d4c170a44010b9991b06793e0c52bd60d2b048a02204316c852b0612ba1e1b05058326c1b860b853a6057306de820ddf22a0828fae9832d0717135530677fe4800b260c2004f802570106e185cd4166a0c9b0b6a8282c1b021e1b0fca82572de8317532aa08240c1a06674184e18326c2d36099b05058342c3e161e4b0f3582e2c2e6a080118d4886ac12821e90aaa0d6c04cd0245418af99a50496015941859282c22d283450124209be04b482095d0f0d8282c14d60c9b06cd8216c166a0dc3388083354a3015a418ba997104f8020dc3059a82a6c2d3617bd3500571062ea60dbd04de8250c166a1fd304b585ccc1616165b05c95210612b60b5b05058342c14d60c9b068d8cf0adf03175329c082cd414d6096b3e008282c16161e1b0b2d9ba0412b9538184009d6041baa0dbd3e0095c0465861734bac0c25743c360a0b05358326c10b62e2306e197a04a303175304698b41c150a39feaf40c2e145c4d6e8184a1826f43fa61f2305c959a06137e788105ca9f2042e696a8186058242c14160d0b064d89d4c17857c818535879acf8020a0b06858786c12b6169b1c6b5e206ee02095d0f0d82c6c14161f0b053585c2c166a08010b9a85e5478317701856a91c02ae030c0b37008242a8e030b3506a19f002b603090d1dbf5ac0615aa095ca580c20042be60bc311948ed2419360a0b06058786c15aa095d3280c7e54783145018b41820f43fba1735167f9f002e20317530fe98b89c10e609850bd182e4adc030a0b06858326c16b66400b300c25741a367a01868582d6c7c4d6a018f058342c17360a5b05c989b1c4efd7c018535879ac14160d0b04ad85a6cc803311906e1510064be223a6bc00c25745c4e2a070f0d520062ea61fd316838282c3c363b4704ae8314c6d623b809dffc256c16b60a0b06858326c10b60d1b197882f0a73ff1753197f8257412360d1b0f058342c3f360b5b0f098ddfa65ff16830fee8f32417252cff8ba9829ac12d60a0b05858256c2cb61fd3043982e4a6eff377105c949dfe2e6617a29dbfcfec4413e397f135f83614170a0c8e9abfc5cd45b860b349cbfc2fc42be6176506728c464191e095b05ad85d6c774e0a0b068587c2c7b3e168b04258242c16963bc91bc8481fe1002173516df825045dca1e1a9ddfc5cd4166a0c5506de8fac43f552dbf840085cd4166a2e8104a0825743d220dbd05c58dd241b8526bf9a1f8323c557f3e9f1a5f8282c3c9631a9185f4d2fe14d60c9b16838ba04474d30bf8ba98786c527e17350f35825ac1a160b0b0b4d8596c1b8608530629821cc137a3b46949fc20047492094104ae87a4413160b8b068587c2c3cd6099b059a836f41b85343f840082fc42ea608291ecf886ac17860dc315af8f37c14160c0b04d58786c12b6222306c087fc455be083d158482574166a09430f3587f4c194a239a956fc200450e20c2111b84f37e10020bf10b458212c14d63c5f0b4887a4411e20b3506a48588419122be095afca57c2e6a0b35041e836f45f3e0a0b0fd58315252bf0a6b0f35825ac14160d0b05858302c4446098b05258934c3d213c5f85f88322c2d16084b06d587a4411e20ae50f4c8b58a5f3f080106058786c1b02095d0598820f446e13d9f90a485cd414d61e6b05058342c4446098b1c604fa7e2ea63dab10d58314c17860dc30b9987f745c4d3c9f842d8296c693f0a0b06858786c12b6169b126b4827e2fe2089d0fa982ab47aee26ef04ee8788c1a4617ff04b7857cc77de1f09182b826941bb60967160f85c74163a166d1ffb826c41b6236ef0b8f4b07e2fe208c90bf6857c418fe0dbb121582b6c7c961e87068285c7a77df0c01063d859ec15b60ddb06dd8276c2be21df104e8882041882171f0bd88dbbe401e0c7e9377c3004113a22af1ab782aa42d521ea906e782b743d1e2fd106ed85eec1b0e0b170af8877c41ba2262f0fd882a94120a3ca70b494d5be113a1f531d378abdc60ae0ddb05838259c5fa233770b8e4e9be180217f10fa987c2463160c7b053d859ec12f60adb0f6d8376c10760dbb0b338341c172e15f10ef887c742e3a09d10f3683104629e09a1055089abc1a660da504798ee6a4d5f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dc90af7832e4ed4263c90af8836ec15b60b270b5385834139a16ed16b458f262c620c850efc5f72663523d00aee4c5fc419f2570936a48364c1016639104de87ef41b860c9b05058792c3c566cc906ed859ec128e52c9068a824942d4a0aa50f84859bc111209d905888bb02a59316e537a4943243f6209b122645b3262f761e17044b8820498a21df0a264c5fc42cf60a6704b387c242f122174a864c57c41b760adb0f8387a1c43916f498bf88d4043f8a0ddb0b3d87c24136215f106dd821ec15b6083b0f4382a5c1a0a0a7904a95b5262ea61dff28c497e242dca764904ae963843c3609850505857bc193617c505e18370c3e5e087316145d9262fe21fff04de85ef41bc616e306e187efc19361fb10505857c43ed60a1b06dd82b6c18f60cfb0f8387a1c1a0a16b90fe287c24109217ed0ef687b243fc21ef4afc4c5fc4958209bd0fde8378c1b861fbf064d87ec4141615f10f25878ac1b7617bb056d8376c18f60947068a824942d4a0aa50f84859bc111209d90b088bb02a31317530ef282054958209bd0fde8378c2dc60dc30fdf87f4c2d361fb10685857c42f960a5b06dd82eec15b61edb0f8387a1c140e0a87068285ae49e121f2f04c182e147b4e0c530b5f82c8c1ba208f904d4828629e13165904d488c6aae131f2d06d687efc89a21dfead84dcec43bca0815343890c22a6131df13778857c2861317f10fa987ffcbc1217ad0fd6859fcd862080b0bbf9ad442c3e4ac106f1836fc3f6215f1315082732bc130c01044e87ffcf8120aa90f5482b3c10163601061787a5cd6a21edb0bc78261c12097c098bf885d4cf8e24ef104058d8042d2e099705cb82b6c1bb6083b06dd8276c12f61df10af885944a3226ef120f8829fc3e3e1eb724888304c3fa6095d0f0d8346c14160d0b0b95836ac19360d4b05e185ccc116649f105f7967c644360ad10f84527c6110a1fb90b7c987c663520ae4a0f8dad4495820de3050f5bbc6cce217f0a778c7ffc1a6e43710b7f9ad443c3e4ac10600822742ea61f530fff87af41bc616e305df87f4c3f620b330af8836ec17760adb0f6d8336c3e0e1e87059385a9c2ece16970543834142e0a0bdd069985ae41ae609cd05e6858341742176306e88821286e317f10fa987ffc1b2617f30ef9834cc2d2e099705cb82b6c1bb6083b06dd8276c12f61df10af894644177e467106098787ccce371911040519c62ea6095d31c88786c1a36491105058342cc5a21fd2be38c7ffcf8627471069b9a8c2e8e3080b0f9682ab43d6e0a7f2118826fad0e3089d0fa987ffc1a460aff040585ffcd6a2171f33d887cb489a20c7eb3d8d2b041bc60c7f0fd8857c45d520d04b9d8c22743ea61fff3b18827741a461e33065b82bfcb8626331375885cfc3fea4ac10bff8d95c112e3a5706ed82db412ce1f1cb758c2fc42fe209bd0fde8370c19360a0b0f25878acbe6236570bff9ad441bc6171f063f87ec42be20dbb056d831ec3d0e0d05049285a94154a1f0904b78222413b20b11058457cc6180217f10b8b82a5c15b6083b066d831ec10f61df10af89464482620c7eb198c30042fe25cc106c98d95c2e2e0a97056d820ec19b60c7b043d877c42be25191063f978c482630c133da885c7abc63095d28a898e429c6317c50bbc5d8c6f0626c310fff970c41a6e7c313518c5bfc115a16ad05df832fc846350511b155f0c6a0a24ac0ae18c36b4aaa16c318fff859fc3e5a0dad06df913442efd78318bf887d4c3ffe68d105d685eb43c6e08cf0b3f828ccf3220b1d0b338799c12ce0adb0f6d8376c19b616170bdd8225c3be215f124e88587c3f62350106df85bbcd3a2177f31c887af4dec169d184c29a38293a30801060082274d6a2177f37b08254c3d7a0d5d04ae9d1443c360c4106428282c10420dcb0535999441b0162d186e5836ac19360d4b05e1822cc190a31a918ab8786289a30b8534705e3462be22ea905825a3463ffe65512aa885bfc958209bd0fde8370c2d360d0b0be59d542aea31f5304198caf28ea325110b8e5ed4613620bb13f485ad46150a6810a5a8c20043c3216850f48858642d221e4110d982b842cd1755185c287862aaa31e352510595461b265250a2a8c7d4c128e096704cb8345469a20b1ca8a8c786c14160dcb05358326c1b860c8533288b88c777d6651840085cd42e820918ad28c282c2d162d90a528c77c4a32215f0a928d414412ba5c110f0d9714614160a6b13d85314612a6745184e887b4419c56451860085fc43e120a71066887aec654e0c40a828c26f42f7a4051be0082cd2ff23089d06dd821ec15b6083b0bb382a5caec14791844e8336c3fb60adb041d85c5c15ce5760b1c8c5d4c12ba1e1b048d8282c3c160c9b0fcd8370c10e61612bcc8c5c2cae021f0b04de8f68ae32309b13e0854646180217f10bd898842fd237c11062057a46180217f10fa9974443fea5491062087ac42f621f092548c26243d120b1d068a90a4619e60a1cbe48c21ecbe22083b0ffe82a5c1aa554918bf887d4c3be215f104e8833443e121f49046483454163a7f1185d982bb2be23089d06dd821ec15b6083b0bb382a5c17ba080306a95ac4612b60b5b05058342c19360d1b11d58370aba2317f11b39983829a23089d066d87f6c15b6083b0b8b82b9c74c60d52a488c204c3fc65c10a888cc6a463a56111844b9bd843ffa0d52af08c30042fe2169704cb82e5c15b60ddb041d836ec13b6097b0ef8857c4c4230c4106d89f04619a21f08ae08c5d4c12ba44110f0d821cc540d6411850882bd28823095d05098e3241235681185f196382902316d5059a5c0462fe20cdb04ed82b6c1bb60dbb0b3d93f863be215f10b6899f861b621f08a3f0c2004166a17350bba82504192173e18ba987c142c8a0c453370825743c36091b05058782c1b961fab05358326c3f360dc30439963843d6e0bef050985cd412322e230fd483152adc359410efc59b86137a1fbd3d70c370cb5c337310b4d5ab8610020bf10fff83644172217910fc8878243dee15f705fb8203c3c02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd81054d82a4414d21e0b0b08858ac16320b98b382c7ffc3f661ea506d2953043c3e0c6f05f1827a47c154305844e87d4c2d860959052c826cc79155505abac857d416720801208285c543e2a089f0f6f82f7c81f141058ba9908143f860bd3045b87fdc18a60a5b0b2d8342c1616098b0b4d825ac1b8647e11ed550816b80a43f8be02ccf0c17855c0585f885d4c128a17450bcf98fe43f1245510fb085a7c14ea0be10bd9858bc16460c53042d8316c14b6165b05058782c1a160b0b0f0d858ac2d36096b19e185e62c7f30b6d0b4f50fe6bbf21df72aa8577e63ea679f90bb6834cc3f6654c1064e93f62f3f31f89058e915442dda0b331f8392b64193a54c116c38282c16d61f6b3d7c830dc176a4af8bd7cc29d42f660b23236052be617e208f7058485d0c3c2216f4be7cc7ffc141e1e5f05ff85bfc187e57590afa92762f1f317f1044e85b0c2eda0b892dbc8f22c14b140f986af82db43f124551049a829d416663d273e0082c8c59fd5b798bf887d4c2eda0b890699825641b4a1f18bebcc5d4c3c36095b046d8e02412b955798fa985db416da0d3306d282ebad2f31fff0fbf833fc2bee0b9f0b6f85ce43ea61fff383c8216c14b60a0b06858786c2d360bc306e1991e4193a1e832a60824fc165e1fb305f0834cc19da1f88b23cc7d4c3ffe4ad9159082ccc79a20c6eb83cc314c10a60aa33274501e63eda178cbfdcc2f843eda1f88b7dcc2fc43ffe1651056885b44ca721f7f067f834dc2bee0ccf05cf85b7c2dfe1eef065f826142d460c53042d8316c14b60a0b0f058342c18161e4b0fa5834ac15560b6b0fb5833ac3c36095b0f9585bac1036089b05d582c24c172095d059c9b2e43d8a0ac506c18dfc2d9730bf10fdc8f31c15720b2505f182b94100a0a490b24821f4177a20a8b05cc2ce42ea64d390f3287e943d8a1fd3040087ffc14da0d0d0f86828343c7a08550af68fe6c1b0221b3055c82ac416914d398fdc82ae4164a61f0b29cc2004abb26839221c82614f8727639301c85c54192a175f2f1cc5a8c18a634b105865d8e62ea61fff0fe18308c19a61ebf06298316c3c1616eb040d908e614da0d0cbe1cc2afc2d460c53052d8342c2d3617391c54510e63bde09ef0fb7980e2d07308010594822a475b60d4eb01cc2fd4d7b263d92bec82ce49fb36ae132749e382afb30b393dec82a8c8d817bd986778328c8d816bd986b2826142ede0a772aa858f6617e2175304a282d143d3e176f0b518871aabb30a0f0f2f82ffc105e0c3f05fa9276616725550b8ecc370cf5d232c9064d507662fe21e890612877c42e320dbb056d85feacdb3224b3fcc51b663ea6096704cb8ed4416394ad9a20096382e5b31f53250c9ac64f23216b304a95736618060d52b66cc29c42be14cd98bf887d4c163a178904c4825b42eda0d1528f48338c1a660d690f528b9cafeb331a9103f57d6618020bb104d0820e42f4957598fa9836ec2f7620c1056d8376c19e6169711fd54d66180217f1044e87d4c3be215f1066882b44131216d1062087c7456a20bb10b338376c15b609bb0f0b8225cdec20c7b04838311c1aa66c19063e997a4106617a4b52cc5fc4128e0b4706ed820ec2f760b671b73571661802505917e88e95c1bb60abb0bdd93a643be24ae905c08dd5c146150598bf887a242f122c8abfccc5fc43ea61f0917e88e95c18f6393106ed8254c15b617bb06d38599c3be21f1d0b5985a3415d95d998bf8986641bb6455104c4825b43be20bbb043d87b6c10761617054b88a9ac33317bb0f0b8225c3be24d2904a953a661802089d0fa98276c2f761e17044b9bd8418821df104a9835743d667450be4cc20041b8657010b4d836041a160ae9139851266113a175306a99fe443d7a1e7d04ae87f643c360d1b05058342c19360b5b05e18370c3fa608c304c1828bad63317f1268c8376c2f7615f10fa4823241a2a3f8b058e534662fe2094704b3834542d920b1cbc8cc5fc449a27a1906ed85eec60ae15f10fa4834543c8e0b470f6d820ec174e0b67057682c72f4331f5304a38265c510d4a198bf88225c152e0ddb041d8251c10f62ee6b60cc2274e032095306ae8338ac83317f104c48587416da1df128f4824bae03317f137b09fe441bb61df104c491542dfd31f5306999dfa62d2e58a90f4b59fa62fe21717044b82a5c15b60ddb041d8336c18f6086704b3821ec3be215f104c4957a6a3222174b2f4c30043be215f128c899144cdd20aa1041c547a62fe20bbb0bdd87b6c1bb60a0704b38256417120b1cb374c300413420a70bd74c370c12e63e19064d52ba62fe21df104bc8254c2e2e0adb2e74c336c18f6221b0f845d3a6180276690bf8593a6180217f1044e85d4c3ea61fff05719cf84d6225b090b6e87b743e0608830641824cc2e6e0b5d0619858cc11fe5dc9068f9ad4492221dff0fe9836b4101660a9285485b94f0d21fc53b5085f143e5e098305e18326c14161e1b04ae8304c3f7e62693b34c36c42f621f09063d859ec15b60ddb06dd8276c64c60c40b134c5fc42be20dbb056d831ec164e16a70f84858342fda09ccbc34c5fc42bde66a906ed859ec160e096731d487c24e35215f105dd821ec3db6083b0b0b82a5c12a60ce3069f859b4682e0b1cb1d4c2fc411120c250f978260c17860c9b0f4d8282c16161e4b0bd582c24164a7dc8b8d4c5fc41b6208c90fdf82c7418260d3f04ae859b44c5616beb354c30042fe209db0bdd8785c112e1df10af88254ce8a21e8906718310460ae168d0bd887c2418f60a7b2c54c2b6c3db616670633885d2a1537529068a582a6180217f10b238791c128e0adb0f6d8376c19b60c7b0b0b85eec112e1df10af88254ce8a20c410f5887c2415a24d298b688338aea5309252e14825743c360d1b05058342c2d160dab064d8352c178609830f979d8a4fb9215eebb14da8a41bb6160704ac87d84b45331a90f485a8a62f7608970ef88254c15a20d791ef385962b85309bd0bde87ef418260dc30fdf8326c3d360a0b05858792c1a560aab05b587dac2f56) (ReplayFast.packedGroup 6 0xb8b32bacc6a496a20ae91129565d610020bf13e3a87a041b2217910fc882424d5c20a770b3b8221410d27a7533f49d2d2f4eb0b230431821e419ee0cab05ca87c2c3dd60b0cbe3ac2fc42ea671b504a282d14113e17ef0bb782214af6a7ed504cf82084a9aa67e93a5a83354164617b90f9588824166957b5860085fc43ea617130bd88310419b609db26889c04415b60ddb06dd85d1c104e17170be3877c43eaa74b50b4482acc6706169eb8dac2004180278b50b8a87c54192a1fef276a85ec418820cdb380882b6c2ebe0dbb0b8b824d43be274b50b358594416461e0b0b7582c32e96b3951044e552d618820b1d12888336af16b5fd5205a562d63ea67fc5069985b442d2e42a10ef8502d6180217f10fa9978d410420c413f6a8336c13b670110b8982b6c1bb67fc52688836ec2df60c070ba38209c2e2e17c70bb6877c416d21f5504a985a2415660b5919c1823bca06a0da90497578d6180217f10fa99f7542e2617b12ecc831042eda0cdb04ed9c0449a220adb06ed836ec2e8e08270b8b85f1c3be21f5504a985a2415663383047795354a06b17533260824642e86348cafeac32142d0a0b6ea7eac7d4c15a21df106dd82eec15b61edb0f8385a5c150e1eb906998318c3ef17dd5b2ea94b543be20ad1057795354f1a965d5a96a877c415a216d13c6a9535419de080114739129465857ed586008310451120a70a76ac20042e2a1f15046f91b562ea609351873829acf8021673196454b563ea60dbb0bdd82b6c1bb608670b4b8259c557954d58400821a43f523a80bc6ac20045aa621d3048c836046da27f58b06ac30043ea615f106dd85eec10f60adb06ed820ec19b60b270b538219c2d2e0967054b831041a66176d058e828749aab171322aa8254c10c6160ca2aac5c4c186a0dccacaac20042ea61f53059485ca43e5208a90fab82edc3f1e16cf048098154171e47950b18857c41b7617bb056d8376c2d2e0947069983454166609250642828641b9617cb05058342c1556095b0b4d8ed4c17f1605590408376c3ff6160704a383454154a1f191efd85a3a8f2b0bf10642828641b960a0b0f2582aacadc16395844e82f74a78a17670fb38239c15ce176d056d87b6c1bb6083b06dd8599c18ce167b0fed877c4abd215f0af4ac217444d56e95844e83574b12a53c50fd185db4d52a67e904a95aa56824a3c110bd98bad42f2e1f97042b82b6c3db60ddb063d8245c177653092892877c2b12b17f10fa9820cce0321f730bb983454128e0b4706ed820ec2f760b670ef88262416397b15860085fc4113a1f5313739a96463160d15062095d643be215f10568826242da20aa105d885ec456a21f1d06ed8599c3cce09fb04738785c162e0adb0f6d85fec120e0c470503948541aba6f610fb98264aa42b089d0fa982f747aa20b69152582acc16b208330b8c97d6412fa5358ac0ac30042fe21fff0fbf833fc1a6e15f7066782e7c2dbe0b393a72834542c8e1e4704a382b6c3db60ddb066d831ec120e17670b4b8585c2f7653090ef8857c43c3e0cd10568826242da21631062087bbc197e1685041085fd4113a1f530fff9739410662a4b06ae85f74dec264e905b98ee6c18de0d250fb49a092b9cb1f53069992994964974e58492830042fe21fff28e28594419a20ad104c485b442d121eef065f981942ece1f67047382b9c15b61edb06ed820ec1b7616fb06038285c2e2e0d0705238345c2cf61ffb0fed857c418825191041082a8417621e1f044282fd4113a1f53233283574ecca1f7333b05d996ff8a09930fd1928928ccb1f53393287dcc13264a658f5e9a292e4cb1f5304a982c8c19c60833055987ffc16d20b59059785c64158a0da92fac831e43c861f2b1b408370ac0cb1f5305fa9609410664b250f5e9ea94cf4957a5bc6885e92cf4b0c01044e87ffcb34a167d0b4291c94177e7da5325283102fb4b16db05ed87b6c2fb61ea7063387c9c2c1a0c1d0b665669618021fff06a985c5c152e0adb041d8336c10f60c410af88208417621e1f2352c2214d1497aa5860087ffc3e2617130f0f82214c94a0c41066d85b6c15b61edb06dd87aecd9b164a584109a292894b175304859e804ae0168a5840082fc45aa60d810fd48246443a617cb05848c6a41a161e1104c585a428e4b262b04ae88d0c6da23fc6a592c227417ba1fa3251290494782217b3175a85e5c3f2e0857056d87b6c1bb60c7b048b82eec410251258af89464413254125860085c5c152e0adb041d8336c122e087b0620857c42f620bb104c95289618021fff37b09fe448f220ddb0af88310410ae17b10bd982efc15062b2b05e156096d78a7fc4b412c804c100948258ffe8354c19fa1717056d85b9aff8b089d0fa9834cca78a169704cb8357415b60ddb050b8a92ad78b1fff06d28eec418dd53c5860087d4c1a6616970f4b8265c15b61edb06ed836ec1a2e09db10409bd842be250e104c9547163be20dbb05dd821ec15b61edb041d87c1c164e16a70bb385a5c16f60a87054b85fd43ea61fff34a287bbcd68a0d330fff85a14f18a0aa51bd8831baf18b1fff0f0f9aa143f121f612fa254316138208d4b062c7e8c10060b52bfa2c5df43d695f458fff96d1417c20b2f06d48874c63523b330f4856d163ffe093eb5a2c7ffc3f661ea506d28787c18de08850fb4878641b9617cb2aa2c282c1a161e1b04ad85a6c4941694585f8822743ea61fff04dc9511418c616630f31834cc17ba160d0f52833cc1b4a1f730f0f831bc1aa636110b3e82c242d9a0bbf064287da4196239e2aa22c7de45c321eb8a222dbee43be20dbb05dd85eec15b61edb06ed8336c2d2e0b7b0fcb8251c12ce0d1504929ae14170a082f3e7c5ae1610026d85059485ca43f1e16cf05e78e01c105d6d858fff9f3e4aa0a1f7f067f834dc2bee0b9f0b6f82ce417ea0bf10fa987ffcd2f26705069982ccc95b23f07064e82c24a9824a853542c33b4127d4a858400830043ffe1f8916c387d8414160c0b0615824fc17c209e105978310463521e83041082f0c4086))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45dda36e8238c7a4e0a8305e18326c2d360a0b06859f3742f96278b336e878b47f8e0ceeb36ecff1c17dd46dd8bee9ab72f5bb15ff0f1682afad5bb17533e6e8282c19360dc306a199802f9bb17530f0d8256c11b6095d0fe98250c12e67d79248887c7ad1bb0b8319c152376113a1f533dce87dcc17ba17dd3bae57d761802164716408251aeebb1f533f2e857c41b7617bb056d8376c164e16a704a38259c1a2a0da50679827342c1a655d04b682c72cabb1fff0fbf833fc1a6e15f7066782e7c2dbe615d8637824e47f617e5d860085fc43ffe17b10fd88310419b67011056d926741b7616470b33833343be20d150568826241b4a0b1d063787dfc19fe0ccf05cf85b7c2dfe0cbf0f778787c127209850b518230c17ea3c9f06e185e4c19360be31f585ee76180217f10fff8324ccd3a499d061a8310419b60adb06dd8599c3be215f104c483334163a599d8b7f9a6763c5a0cbea4cec30043ea6601d056d836ec2c8e15f1068a85ec419e6551d062059a7618021f530b689c0443be20c4106dd85eec2f620c35056d8376c2d4e0947166882f32a93b0c01044e87d4c3ffe452d0fbf833fc1a6e15f7066782e7c2dbe0b392f569feb4a3da75ed3b0e9c47410660d1306a98254c167a0bdd3054859f41a2a0cf32a8e831042f6272a0aa8ec5b6c17b670110f6d85f6c3d4e1f271ab25c476113a4c4d29f6977b41aa60953059e9287417b9761d860085c5c152e0adb041d8336c10f62880a50ec5fc4113a1f530fff9d2d41aa6420d0559859f4c03a0adb06dd85d1c104e1df12bf687d542d120b75049f5807618020cdb059385a9c1882160d0bd883732afdb0c010b61857c42f620c41066d82b6c3c4e0c0ca9f6c22742e2641252b3682f72bbdb0c013e4893444510175ed8bb38239c15ce0adb06ed820ec1b76167b0fed92942a3db0c010fff82efcd4da4c4d227687af4e9da1717054b82b6c10760cdb043d831043be215f1041082ec415a21e1f0f7782fd48d4974ed8fff9d2d4841a552ca276c30042fe2089d0fa987ffc8cda566d05ee85d9c3ece0ae7056d87b6c10760dbb0b7d8301c1a2e1fdb0ef8857c418821651056885a2410420bb10f778264c3c3e088504a982c8c15660b6905ac82cbc1b520ac5063c905b62e561f2b05058782c18160bcb27c6559b63f466a9504a9519b63ffe41253fc89f1b2d4db1f530419989b42fea446cb136c7ffcd8da7c6d8ef885b44aa596c6d8fa985eecff220ddb0fb98874288db089d0fff83574122660a9068a87f34197e76a13ad65feb6180217f10fff826243be20dbb0bdd821ec15b60ddb041d8336c2d4e169704a382a5c18820d152ad694cb4177d75adb5a287bbaab5b1f530fff85ec4d35a6a8506995a6b6113a1f530fb9833ccff220d530b3e82f32bd5b089d0fa9833443be20dbb05dd85eec10f60adb0f6d8376c10760b270b5385d9c2d2e0a3b05bd8251c152e0d153d9691cb43f124f2d0b59834cc3ee60cf33fc88354c2cfa16cd0446858329e5b089d05a99d2d4ca5a0bdca396c7ffce6597b2d8fff82efca65a1f893996c2784127d532d8fff974b41b4a3fb10637574b63ea61fff0699823b4aa5b1fcd065f594b63e7a3a98a296c22743ea64d8d0afa9d0b419a21df106dd82eec2f76087b056d87b6c1bb6083b043385d9c2d2e0b7b0fcb8249c12ce0a97214696232845b534d2ea690534fd9a3fb121a65d0b63ea66e952ce6820ccb12a09133054976641a2a0ad106d2833cc3be20dbb05dd85eec10f60adb0f6d8376c107617fb0f8385a5c3df60a07054382f9c2c2e096722a882a5c3e32544505b69e3e441624cd8ace6d31342eda0b393b665c736113a15f1306a90736f6c20dbabf66c28dc3f9a1636b766c2bbc3f9a0ceebb66d8e543ea61ebd306a98834cfd274b5210682acc18c67ccd2fc696332f99b0c010b8985ec41aa60c410ffe9cd349a9944cd85849e336164a17f8ac66c30043c6a4d4d39a68310410420bb10bd897f54cf1a414d2ea694d34d69a1fcd0b1b9a29415dd6b4d851b9a29419dd734dbd2685fc2a69b1ebf0fe6821fa869b1faf0fe685ebaba9b1e9f0fe68267a9a9b0c010b61820343c4e0d27056d85f6c19b6086706b3831045cae0b1ca0a6c5efc3f9a0abeaf26c200417866a810b4d836041a160ba911645e93619b609db056d8376c1b761747041385f1c3be21f550b448ce0a989b1f530699962d4132e4fd506ed88202b09b0adb0f1382032909b080106c093e347e521def04f782572bf1b175f0fe68237a9f1b080106c087ea41231678d867b87f342ded7b8d85f885d4c16120b45044f85e7c2ede54d505dc5f636888a5815059c9e6329b1b6a593d8a8345419a257590ef85e6368e1a0cd10ef8836ec177617bb043d82b6c3db60ddb041d8219c2ece169705bd87e5c128e092704b382a5c1a2a5759224690a363ea608332c4a8244c8aa27c912a46c2db4c91b16c3040651236113a1f532c46c34cc2eda508d204682f72a11b1fa31e0885eca811b57510b899f2444ac96f0d844e87c4c1aa61e7d058259c3618c608f8a386c5fc43ea67b150afa9ba54b41a08332c4a8244cc1525d99068a82b443d4a0da50ef8836ec177617bb056d87b6c1bb617fb0f8387bec140e0a8705f3915443e321eb905c482db4860a3092ad06d8e543d7a60d50b1897034c41b0bcf2caa5083610c61e632c5a57036e7ea0c010bf887d4c3c6a3c430bd89784418820d33066d8276ce022176d056d8376c1b761747041385c5c2f8e1df10faa9d2d42d120ab319c1830dae7eb17533a7a8208c184665f4befac5a2c1b9609190fd48af8417922dfcb2fac30042fe21f530f1a973d410fe17b12f08831041a660cdb04ed9c0442eda0adb06ed836ec2e8e08270b8b85f1c3be21f553a5a85a2415663383059f573d619aa6cf58b268ae9c13d574f58fa99c3d441021fb106ed8299c12ce0997155e5c3d62ea64fd52c5a82ccc2eda5975042e85f4c3bee0a9d1c548247c13de0c9b054d85a6c1336088505058782c1a161f0b0f258332c2f96) (ReplayFast.packedGroup 6 0x1e5f05ff820bc187e531385fa85ce42fe2591304c4877c41b7617bb056d8376c2d2e094735f15644e92261ff527515244ed4b21f1d068a8599c124a0adb0b4b9178adc27082d06a787a7c2ebe1ebf0b9c82fd42fe277e33609826243be217bb06ed8251cdb460d14b609c30048aa20ddb04ed85eec3be215f1066882b44188220810677820841b420c1f04429cf8c9ec65ce2bbf1c7d4c1066176d3bf49cf8cd4b26be3868a824948bc573e38ffa858faa7c716d104b6877c41b7617bb056d8376c10ce09672ba8915428bc70c010bf89b68c3be215f1066882b44131216d10b449fa8ca3464ba33f6a820841b424ae33d71c7adc146e082d0b1b52b8e113a6ce30f8f82fbc110a6fa327515738ee1c6089cb671c7d4cecc60da5069982ccceec6082d0677826149ec6163eb871cad441bb608c704e3826d42d6a173d046a53d8edf46089cbbb1c2274117e0a1f057785a8c150a723d0bee878fc3fea3f1315a88e4c43e3a0ddb0b338799c137609c704738785c15b61edb04da82f7411c617fb048387e5c18fa2f310b8c997a2ecc74ea3044e87d4c2d861ff515a887c741bb616670f33827ec138e0adb0f6d826d42d6a17fb062382f1c140e0c2705f385cf43e3217a50bda820cc12ea0b69052c8310adf471ff515a88376c138e08e704da85ad42e7a4a6505ee52e8e3ea620810f528376c1a660a6704b395d42db470dbb0bdd95d6415b60ddb0ffa8219c12ce575122a8825b49d4551a38aff85efc105a0abebf51c283c19ee082d0b7b53a8e2c7e1f3f0416878facd471fff0b7f828b4177d5aa3925885e4ad5470c010fff9d7b48cfa69830bd887ec488466c23068a82494d14616ff249183104e022699cb451c7d4cca460cd10ef882eec2f761edb06ed82dec194e0967369192c8c2eda096d069987dcc80454b23860087e24163a09c1056685d34131a4022b691c7d4c988679830fb9834caca471f53246e909f41a66176d393e5248e3ea60cd10ef8836ec17760adb0f6d8311c16f66a230bd287dcc3c6a4c42bd11c77acaa8a0beab511c7d4c3ffe0da5069991cb43c5a1f890476832fad84709472fae8376c19a217bb0ef85108e3c4e0927056d8376c19b60c7b0bdd946443be140239a6d87fd42bea6dc306d292374b98617393621829043f3a0c5d059b877dc153a0d9d1c54829bc62923ae2b6e1c7d4c2d860d33213e85db419a21df106dd82eec2f761fbb056d87b6c1bb617db0f8382dec17ce16170fcb8259c1b8e1eb90fc482c743dc22c69066693f74148608e30bd95730e2fe2089d0fa985b0c3f66083306d2923742e720cd10ef8836ec177617bb056d87b6c1bb617fb059385a9c14760a0705f3915443e32086d05c490c147aca1643061b87f543e6a0bdd0fe085f7413526c430b4f9a50cb287320b0f375a50e100261430b948d66c105d6143aabc9390c1222163f332187cfa9c8717530fe988d24740d66438f919690c13066418ad21c2f0c19360a9b05058782c185625490fad8f6441a316c439ee4826ba98871f532dc1820cc1b4a48dd0668877c42f760ddb32ae95d648aa215f504b695774f5ba4ddd237e824e452e26ddd29ee8c92ab7071f530fff834cc84fa0cd10ef882eec2f761edb06ed82dec124e79830b7f9b9f4d3397983abac85db44ac969838fa985b0c2be20dbb05dd85eec3f760adb0f6d8376c2fb60cdb0f1d85cec2bf617fb048387c1c3d0e0c47059385a9c3fce091705bd87bec150e1f4706538585c3f2e094704938259c1b8e0d150492943f4aeb215f53c0192c0c1a66427d0bb6833443f1209e12e818203296071f530419833cc8aa209cd04b685832ba070c01044e87d4c1a66427d0bb682e0419a21f110fc4827043dc21ec10b8c9280c1b9a4fdd0f5a8583417ba178d0f3e831f416c608390b5c95e929407089d0b6187f5417ba0ac3320185e943fd20b050b5c8358c11f16403855282064107178038600822743ea616c3057187dcc1a660b330bb682c742dda0b4d046694ff419a21f8904f082704101a1eb527ee8c81aa7fb0c010620878d42ea670fd2aee9eb749bba5afd0568907f411c617b3054182ce4cdfa0bc318938326a83fb089d06ae87a4c154a46fd049c8230ccdfb71d90ba951bf62f5e1e2d06b756bf6113a1f892e9e9b3f41aba1e93055285814112217a0b67ec22742d860bdd054987ae41ad20b7904068238c14ea17b2b87ec5b4443ad50fd8600822743ea61fff0fbf833fc1a6e15f7066782e7c2dbe16ff0f16832fc2da2417d0fb9834cc11da1f89319e82f743d7a0a930f0f87ae4150a7d3d059c87bbc8e5a0c410410877d4d149417d8fff9b9f41b4a615cb73ec7d4c1a66427d047691cb43f11467d8b4b9784415b617b106dd857c2e4fb0c010bd882b34a969427d860087d4caa7a15f106dd82eec2f761fbb056d87b6c1bb617db066d878ec2ff609070f8387a1c188e0bc70b538219c2dce1fe70b4b82dec150e1f4706138329c2c2e1f9704938259c2bce0c410699916f43ffe79bd0b7f516f63c6a76bcbcdec22743ffe1e353b5e878b4197e16d1047698cf417ba0c35060e82f32ed7b089d0b6185db4aeb20b1d2e5e87e242da2601d061a82f7456e268dd0406572f6180217f1044e85b0c2d125d3d0b8c99cf4c03a0c350f5082e8417ba0ac3041c85e94f1a216b906b185ecc157a08f8b39ec875c1a9a633d1beb82d8c2f1a17b30b3a85d52c67b2b7104b185e32fa7b0b630fbc574f62d860be10406534f61a860ad5047a554f6180217f10fa987ffc2f621fb106209784419b609db3808834cc15b60ddb0599836ec2cce0a170bcb877c415a20989241e96672e47b17533c1e85e4c10b60a5b05058342c12b67cdd0b4d87f4c2ce60dc2bc1ec5d4c13c66b110fe9520f6163a2b510b76857d4f7b9403db2ba8247affbb17530fe18208c2f254fdd844e8adc43d6a0b3d069e8f49af7bb7add2aee93774c7ba0c3f29eec78b42ebd63ddbeee820bcbbb97dddb6ee97776167245dcb6eec78b41a9d4ddd85ff878b43d7d55dd8f2f878b43d3d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b93955829742cba082306118288c17a61def043f97aac97561ebf29a687d44b8a2080105f88302c3c960d8105848275411626cf4a5d5c22743ea6096d04c68218c14c60b1d06ca915441a660bdd0b7290764a81608f306a9879f419aa1fd90482879bcdf260b1eaf55c7ee4fa961f2b04b68218c3c16455105e583094115e0da9048c5caae1802089d0fa985b0cca56096d04c68218c14c60b1d22a8834cc17ba16ed0b7290764a81608f30f5e8354c3cfa1fd9048282034b0a60d55062082084d8567d2b05058372c8656176f1bd882aba865754d5048c5f4ae16d61f6b04ad82ed462323d810f57594aed856582b2b158c464113e1e9f04cf97534ec560a0b06058786cbce636d111a15d8ae14d63b22ab15c200412b60b5b05058342c1b960a6b04858346cbce617150f8a97e3412696c2b840085d4c165208a90fc78263c911617b8ac15c5d4c2ede1f6f0577833bcdd9a272b0fe95ff2e3ea61fc5063191e2a9f971fb90b9587cac14161e0b06058786c17965e72a5e5c22743ea674b504a982f74a8163c1136369372e7a4e0d32bae5c2fc42fe2089d0ba98594419a20ad104c485b443d126e9505ee87af4fa9652cb05a287e3c113e176f0f4f8267cba9a72cb04d18d8aae5977f0b0fdc54b2e2ea61f533ea587f4c12b60b5b05058342c1b96172b048582cac1a366f4b2da582c8c7aa274b506ed91544106667e8b7a5c263c3ede0aef06779bb3412ba0b95147356d2e10020c790fdc82ca4558e0cf93a45979cafa9717530fff87f0c18460a230ef787afca69a1fb90455832ac1a161f0b060d87bac8471414b8bf8822743ea6467d36119312c19a20ad104c485b443d126e953b0e82f742e2674b52ecc82acc10667ccd38e65312e3ea61df106dd82eec2f76087b056d87b6c1bb6083b066d82dec3f2e092704b382a5c41f60d153dc585db48f17428d06995ee2e18021f53058e9154419e6508d3cc194384e3997d8b85f885d4c12060d030be982cdc3bee09c3064d8266c14161f0b0f2582e2c7bf9618b8ef882eec2f761edb06ed82dec12ce20fb0fc459a2e13da0cd5047a5ea2e2fe21f530bb387d9cebda0adb0f6d836ec2c8e1667063392a443be1748b840085c543e2a089f2fc68237c8daa1feea445c881c3fa5708b8efb829dc4b8e220717c05fc2e2e561f2b05058782c12b6166b188c87a7c133e5d4d17115ac2e3fea510b0bb387d9c11ce0ae7056d87b6c1bb6083b06dd8591c1b4e16670633859ec3fb61df12f48857c2a2176ff306dd82eec2f761fbb043d9f24415b61edb06ed85f6c107608670b4b82dec3e8e094704b38371c152e540b068a9c3cc19a2680aaa05c5fc43ea617890b128d9a41639680b8bf887d4c13121e89058e915442ee653ed2ba85bfce2fe2089d0ef8857c419a209890b6887a24dd2a0bdd0ffe9d7cc15b617470f6385c5c11aa7f4506a95d7ce18021f53066d831ec10ce51910620826841b426ef3058e8287411e6177324125bbce3cce09670f6d8376c3e8e09c7046a87ad2b5e7505926c65abce3ffe1f7f067f834dc2bee0ccf05cf85b7c2dfe311904ad82d6c14160d0b06e58242c1a364b733f395c3ce1802089d0fa985b943ee60d33306282f74e96a177d0ffe8218c2d661eb5286287e2296e70ad10fe2877c41b760bbb0bdd821ec15b61edb06ed820ec3e0e0b270b5385d9c2d2e0a8704a382a5cd28a0d14a0b9c318c1a657e738f77979ce9f1a1e190f748246410d2095cb339c5fc43ea66693066285b943d1217890fe2830942c4a0d8920ec877c41b760bbb0bdd821ec15b61edb06ed820ec19b61e3b0b9d8241c3e0e1e8705e382c9c10ce17670b4b8595c16f61f4706138329c2c2e092704b382a5c2d720d330fd9878d4ab654db38ef58d27c17d555b38fff9cacc41f60d370afb82e7c165e0d390bfa9957417e24ab30f218370c1936099b050587c2c3c960b8b05848c6a45bf94ab39a5b83002e5671fff0f06978cc3efe0cff066782e7c2dbe0bbf059787bbc1a7217f5044e87ffcce660a2d0fe685bfc197e0d8d053182f7412260d53040e8acc2ce671fff389985bfc113a17b5040e9b4cc1b1a0a6305ee8acc412260d52b699c22743ffe64d3048982f74127e3c1106ba9a4ce2d7a49338b9e82d4ae26709852a60832748f820983256c578ce3ea65059058e857d42ee608f322699934cd1260b39040082fc498665fd30440832041a1208b739e0530ce100217150f2e8227c3dbe0bdf061f8237c3c5e1f6f16958a39c130a098314b357f4ed9a653d30f3b87e3c2f3e0c5f0f2f87a7c2ede0985149552f4e3bee7ed3050754f4e180234b714b89174c2cba1ff70f5f879bc5396179516955174e180242d32f4a99b4c1a0a0bb1062082904de827ed3840082fc41b221f91053b82614fe4166d3840082fc494420d910fc8878042cee0a7704429fc8285a70801059485ca46b356cd385a78267c10fe16f72aa85934e7c2e089ca269c3004113a16c30486826341b1a70fd06ca82c8c1b260d533fc8859f43cfa1ebd0fec82414101a0b3904488855c188208210bd0858c4b0a6465332a99554c133e4552aaa9d894ca2a56553a829858da8aa7515305a7821fc2dee17bf1dd887ebaa2a717532f298208c18465cf4af29cb4ac2d1e0aaf0537831dcbfaa68a4a329d464ca0a662533629879bc19aa39c1069a5894e2f3e30430f57824446ad16c53840093e4c16521729045482edc8f2a0b8eac29c26bc3fde1f692fea8f54aa0a716d70f6b82b5c19aa088537c9c7da465254f938ba996e4c12060d0323c9c77dc79860a6eadc9dd64c2cee0877063b829dc1222449906d48a3c411860d2517d45d64e180216c304068855cbfaa0c4104108eec4d14a0aaea8c9c7ffc169e08df04cf821fc1a5e1faf0596834e4f4456693bec695274d54666a320499a24c2da2096d0ef88b22c1b760bbb056d87b6c164e0b7b0fa38329c2c2e1e0d10eb5a24ea1260a7f0f16822faa1270a2d0fe6826fa812753e33f519468cf5c65b13370982d3c11be099f043f94c4ab627) (ReplayFast.packedGroup 6 0xc7b053d825ec15b61edb041d8599c18ce0b973e639056c52e17cc7849c9056c1add6cc78af9913ece68e78c70fc792d1c133d78c7840091d1c165217290f94822a43eae0bb70b6782f3c133a0b4f05168e01c1aca3ffaa3a3dea1cd68e0b393ca35ad1e145a08dea5a3c28b4f50d73478bf89c0448d0e0dbb0bdd82b6c1bb60c7b04938259c5fa26b870f845e51e2fe20b853fc387c2418f60a7b0b3d879ec12f60adb0f6d8376c2fb6083b06dd8591c3c4e166706838319c13b6080705cb877c42be2468704e899a1cad0e43870b3682c743e3a621b068a8fd3c145a16370b7b8dfcc3f5d7f87982b8376c3ff60b0704938259c182e2fd13ec390e1cd70f17ed1ac752e1e113a0c930579835f4179943878516878fafb0f1f530b369fbecfc366b19236c82c742be216e5041985fb45e1e0dbb056d87c1c3d0e09170b5c8c8ac145a55db050f55a1e145a087eb343c28b42f7d468792c083002f50f6efb05c282ce4850e628704eb9fc1ac50f4dfb3efd50a1e100217530b8a87c54113e1edf049a9f00414d61e6b04b58282c1a160b0b04ad85a6c2cb634fabf83d041c2d3e166d39fd830042fe21f09063d829ec2cf60adb0f6d8376c1b76166706838319c13b61df10af882c7413a216310620882042f62099f26ad9886cc4a61e431dcd5041e2d3e166d31038c15cd6320ddb0b7287fec160e0967060b82c742fda2f0f31298267ac40f0c010bf887c2418f60a7b0b3d879ec15b61edb06ed85f6c1b76166706838319c13b608070ef8857c4163a171904e8831042f620aa104d08267cc43617d9312952feec4360d14b9fdcc15cd6320ddb051291b62fbf708012aa88780497a54dfb8bf8837443be20dbb0bdd82b6c1bb60c7b04938bf443e127efb0b3699232fdf746d904129ac62ddf71753052e87f0c104608b70ffb82e4c10b6165b050582c2c18161fcb04b582e1410020b39267dd99443c320d81069082cd289f717533bed9edec14ba165d0fe18208c17a608b70f5f937741726165b0585825ac2e7226a31ed55edee10020b853ebd82ca42e521f8f0b679b774700d7d7b859c9b5eabaf70adb369d5b5ee10021753269d9c9ecd1265a7b0b8a87c543dbe175f046f824d44f560a6b04b582f0c14160b0b04ad8596c18a608530b998901ab4f76cd32f4a9a384f1c1727b860087d4c8cfa47bb17e88d11c1bb617bb0ef8857c42ca216310fd885ec4a3220c41063d829043da20adb0b3387c742e3a0bed069982ccc1ada69daa3ddc2004180217f1369d82b6c1b7616470413877c42be2165106d887ec42f621f09053d859ec3cf61edb06ed85f6c3e761dfb068387a9c13b61727040387f1c1882160d052087b442d820bc13e5d85c54192a175f0fb7878b4bc717cbbaaa89eb743c5a0a37060f858fc2ea61f530f888c92cae760da5069982ccc1ada7c9919c185d0c15061fd31cb382f0aae77089d068a9f2643c860c39051c85c6410b20819047e8ce0c3efa161d0b665b4eec27617f0a69dc5fc413ae089f0bcf957743d3e7c3b2f1d857c41b760adb309dc31ec19f65c3b0f84578ee180217f106d885ec43e120c7b0b3d82b6c1bb60dbb04ed877c4188216510f6898f62f877292b3669570ee1802089d06d885fb42be2626906dd82b6c198e0b270b538245c2c1a1ecd0bbe9bf6c3d420a34b7edc7b244fc2421abbedc200417e216810f40836443f2209090efb87fdc3c020cf70f1682e1416727f20b6edc20043c320ae919c95576ef3b61faeb2edc370c62927d78bcedc230c3ed27ae0b4edc57cc2d3e0d5f040091b6c16521729045487d5c171e098f25ad85b148f2946dba26d82cdc153a38a9064d82a6c2d36099b05058782c1a161f0b266dc792c199617cb05c5900f289b7081f061b9a36ab1b709e30bc95a36e100217533e4c912942e860d810fe982ba44cd56f5bae7485fc29eb717f104d882a944211675b93358c4628eb7089d051c82bcc3efa0818a5adc20041652172904548263c548e0bb936adc9e6c17954d5b85f885d4c1a8a0b450f2f8267c2fde15f30bf18370c2ff228b1064d5056eb8b61f52bf2dc5fc43ea64c5b218d9d06c3e120c7b053d825ec15b61edb041d8591c2cce0c6705cb83454b8b70da5310d8bbaa98b717f1044e87d4c2d86459b046487d242e92639b258d82c742cce1e67056d87b6c19b617fb048387f9c2f0e221b0b8c85f643c4a0c3905be820cc1585639b844e87d4c2d860d153c8c8591c10660adb0bfd89a9a8b370c010bf8822743ea616c30f84831ec14f6167b0f3d825ec15b61edb06ed85f6c10760cbb0b7d8321c2c8e0da70b3387cec3d760d0705238319c102e0887040382e5c2e32671b068a82a941b4a621b0538834cc163a0b81055097d642d663d310561835741ad1671b8fa985b94c8364ab3160c82c7296377a1b320d8886c76020da6a18dc7d4c1ba2451b182b9f86c1bb60bb30fc3878928a3717f10f84831ec14f60adb0f6d82e1c2cce0c67270d5f86e2fe208c92e508c15a9c371f5306e88789410661e6d10ba5e86e3ea60bb3320d878943f4e083b04235886e85221f52a10dc5a943d257c1b84d28bc3c1a2a641b058e5d06ef2321e6d358c5906efe221f52a20dca81c3ed5781b85f885fc42ea617090444999cc3de609f30af98299412ca176504728339417ea6af32cf58283c3cbe0bff0aff87adc3fa6095b0bad8282c3e16168b05a58f7f2abd717f10f4485e241b12618aacf5d6bccd6167a8b3ec5993acd5d65eeb045b9e5aabdd7080105f885d4cf2d6096106b0834243fa62e0d04ad5abae100216810f4087fdc5f020a7704ad82d6c14160d0b0b958346c81d564eb8568877c41b7617bb39b582b6c1bb6169704939ff2a81d717f1044e88d1c4b8e0b230b1e825743d7a0bdd39b5877c419a21e89374a5cdae1b760bbb0bdd821ec15b61edb06ed820ec2d2e1f9704b382a5c9795796b8ba99052ceb961df106dd82eec2f76087b056d87b6c1bb6083b066d8241c3e0e1e87059385a5c194e1f9704938259c152e1e0d25e582c8cff96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xafb0f84831042d4a17ed3bfbc5c843d9157f78bc9878b42f4547f78bf889aa456a217ed0bb687c22e7ef17530fa9832742fba0b39235b8283c2be669b7053b9c5dc2cee350106ed8251c12ce0997042b9addc3f6608d3069982094e9ee305b064d85a6c14160d0b0b6585f2c14b654d70bc987d0c114a0ca3337e833dc2dda36eaba7bc7b8c2dee1fb10af882eec3db60a870fa38329c81ee60f78f16833da81ef0c0106e89925c3cda0b630bc685ecc11f21e350be087ed42ea96b77bbdb98ddc77020a2d1e6458dde1936169b05058342c2d961f6b0bcd85f2c3c2654d7062682134122208c30f7a5c5de113a1f532edb9dedc15c617e30b7b919f4ebda0bdd303b8326c14160aab04ad8be0416660d3305f69b1dc18ee1f691f505b1de19860da5192382bcc15b61e5706dd87b6c3be215f10b6d829eca32160778ba98ee0417861fd3061e9b65c12b577b78ba992edc77020bc30fe987f74b546095aa5dbc326c2d360a0b06858ed1c14b61792aedbc278c2e4a17f905558282c1936085b05e187f742f2569b7843497cdc15464397043c8282c3e5616cb04ad8782c5f020c5b2c6d942da8d6f175306c993f5cce6e0a77043490e5c141616cb05558256cbe6e2f81385b821e43e561e0b054d942dc1b86573716495c2de3fba3830a85bc2f2c15362a4719c0857a2be6f3b810f6282a6c4f365f56ab9bdbd5c2ea56737844e87d4cbfae5237349b964dcf26e1df106dd821ec15b6083b0bb385a5c152e0bdd0489905cce969793786e899e32b26f76a133c65a4de113a467d3af69d3a4abd60bdd3c0d82b449faa0c9304f2877c417da0dbb043d82b6c10761657054b8feb2a46f089d0fa9857c41b76087b056d820ec164e16a70bb385a5c152e0bdd3a5a8318c3cc60d330b068244c95ae0d52afebc2274abae1f52a7ebc22743ea61ef30532825946232095b06ad8282c3c16172b0b5587e6cbeae0a77386b85fe42cee55d79a809795c1bb6167b04cb98b5c2be20dbb043d82b6c10760b270b5385d9c152e160d05ee9d2d43e260c6306a9834cc95af678d0b3e82fb43d9962d78bf8826c417621f093c0d87f1413ca2382aa6bc31dc2bd20aa5050c85ea410ee1f3912ad5c35e15c60a133b5087e34cf197f57848883242beaf6b5705dc5bd5e3f4a17250fe98ee043d460a9b13cd87ee2b6af0b3925ab5ad5e2c7a1fb8a5abd4d5cccae6ae0a9abc327482ad635784db9b55ceaae17652e8b5b55e1ae20b650bb85d55e10960c4b05258282c1a160b0b0f0d85a6c12d67c04a8abc5fc4f82e1f52a0abc77d4ccae4656af2bc22741ba276a10ef887c4c839966578bb29c65a8caf505705b283214b0ae0c9b0b4d8266c14160d0b0f8585b2c2f961e6b05c585cd43c7a16191d60857a2b0af0dc305e18ee0490826396a82bd5e5c1786083d061e8246410561f0b06b585cd2af2f169b068585f2c3cd67a96adcbc30042fe27c91308893444eb2d63978ba18be02872f172b064d89c8c10f16d9785058372c1231759786ed857c43be2167b0b6882744d32f1f090f5883102e32f311904ad82d6c14160d0b06e5829ac1a367a97365082572cd2f1e19043e82cd2f52f09190f1e85cd2d52f0835062052a5e2fba3d5105918798c14ee0869043c9b25edab60918a64bc77c42da23756aa4bd3f9c16a564978bf887d4c2cf6096704cb8ad442e3a1e6d04b69b05a812f65173b8b5fc5e14160dcb064d88d4c3c3177178bf88d9cc7fa64e170ef8857c41bb6167b04b38ad442e3a0989046487c22ba2f0ce53a8b8c4629a2f250904ad5d45e12b6250910535945ebc2e0c00a28bc5fc43d8e09c7056d8376c18f6096715a885c7416da2128af0bc7e8410c20c40a70bc239c112e4816ab0bc5fc43ea61767047382b6c1bb616670b3d8265c56a2171d3e0bc2db41ada6c179da887c22982f0ae906c05d05e2ea617d3059b877dc71523e0d10785a05e3dd2095ca40bc22749fce611105a9826d41b6a177d0b5e82f729fcf3a63044e5df9e17ba1fa3069959f9e180217f1112594c243be215f137ad836c43d626b190afa858c42e920a31052085b041b8259e70bfe93e9ab3cf0b3938f385ff4bdcd71e78fa99cb6415da08330b599519abdcf17530fa9831d41ada0b5906999934c3f66261705719614cf9ce0c23043f94d34b9e97ce78ba99dd9c89ce0c5d04818340c2fa64792a273d439caece0d4f05a785a3c3f9a3142a873c2fc41212678d0b7b831dc19aa08c320285dd9efd9a2216abb3c2fc42ea637ab211697f54bace0d4505a285fbc2c5e17f91d098804abacf3bb110d587ebc4c56272b1c6b8fc828acf17f11d2b8bf441bb609db055d85eec162e1df10af88dd5caf4e0c010bf887d4cb8b2446706d88886c136208c9051885c742d821e670f6d85e1cc8ce08330f599519ee96a0992b233c865c3c4944678bf887d4c3e120c7b053d82b6c3db61667063385c74159a1773050e53e9e3c6a0bf523d355e9e1a2a224b104351e9e180217f136638283c3cbe0bff0aff820bc3d6e0c3f3513919f4e68e46270f84831ec14f6167b0f3d82b6c3db60ddb0bed836ec180e0b870b238209c3c4e16670f9d877ec1a0e1e5704ed87f1c3be215f10fd885ec43e3e0c41052087b442d820bc106e082fbc110a43270b7282ce43ea616c314b8836941a665727065782d6413661f8317c855c9e3e7e0d6d19c18eacc1b523a1305418874cceb651112f2650c9e1a2a173926939e49c52e14d278fa98789417660db319c187cfaf24f08010fa9828941a660bed0f889989cae027c9906c08339462320a112b13cf01c12b566278f2191d6a8c4f0db10af8975ec1b756a27a9139a24c93b17227920d85fc2a44f0c010bf897b1c8b8e1f09063d829ec2cf61e7b04bd82b6c3db60ddb0bed820ec1b7616470f138599c3d760d0704ed8201c172e1df10af88345413a22081062099ba415420b3914b887d4c773617d90b8c828941a663f4f047985c728b8f305706ed87fec160e092704b38305c5fa2173918478a5c2bd8f17f1120d85fc43e12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x403f8b9c9b77cf90267df25ef53f7e2fe21f530b3696abacfbf45df2cef51f7e10021735059a8250478314bdf840085cd4166a675f0b6a8324412820d80b6efc3394ac4e3118baefc36042bd217410b0c5177e894a168335405677e2c16170b0f0587c2c11d60b1b2b6f5077e10021735328082cd2ddbf1f6b067a53b7e3ed61e1b2b6fd8d7c12b966dfa82b9767c975e095cad6fde06c9f4d6adfa36c87c2295bf080105f88320415020d6105b0834242c020b01059c9357aa9bf0bed06d28344c15e578df855585aac14161e0b064d8246c1ab624d6a06fc5a2c17160a0b0f858786c12b6099b126b59d7e2d16098b05c58810c14160d0b0f858786c7785635f86a182b5415e97d5fbc67877c2babf0a0b04ad8c4629abf705f0bb2832142d0a565f064e8b6442d16098b10218282c1a160c3d0b4185b2c2f9616191be3857a2acbf175316c885a2c3d16098b05c58810c14161e0b068587c2c3c36095b066585f2c1336095d06e18250c177a1fd30b0c8260c2cd1705fa02f8c464b4a2095aa02fcb644ff3f168b04c582e2c14160d0b0f858786c2f96099b1e1956e7e5b4655aeb5cfc372c2f960a0b06858786c2d366d6f04ae5767eeb3e0dbd05de8fb42eb3f0dc33e0085a6c166a0d0b043e89cc2d33f0bc311948326c2d360a0b06858786c2f96095d043e87862ed3f51570b8e55a7e17e217532c4f83424116e429f05e18370cdade0983330050a7e1936169b05058342c3ed61e1b0be5825743c320bbd28575627e2ea672ef36f782f4c923e1e19048c82ea4f63e0801064d8282c18160b6b0fb5959baf63f080105e185a649a3e0d8106058242c14160d0b0b458352cb4514d1f8400828841922168b050582dac3ed60bb533d75247e10020dcb05058302c3c960b6b0fb582ed4d43e761f86c09087c14220cf4a30fc798c2cda0dd1250f5a87e63523592a50fcc54412aa30c8a90fc2cd48fc2421f9e0c82002f83f17f10fa9824b42c5a1ebf043f8798c2cda3873058f8224c12a617170f8b8225c15b61edb06ed831ec2d2e1f9704b382c742fda0bed26e587c22d7df0da9056282464dab617b8b1f7c20043c32091905748da8adbdf55ef064d9c1bc7d6155ef86e18350c1002095d0f0d8246c1a360b1b05058782c1a161f0b06e5823ac2ed6170b0f0c82464176a0ba933d783602d5df0c410460827c2e5df080105f885d4c17221791048487fdc2e025b6f0f0d8246c1a362da305058782c1a160dcb064d87b2c2d560b5b0f0c82f0c1b866d6f04c1857a45f02087335c756dbe12ba6d6f064d8282c16d61f6b05da934f2fadf2f810fd994d3adadf175305e18370c13060bbd04a18b232f2df089d0696824b42c5a0bff0f5f821fce69e7caf04499d2d49cdf1e7d3b37c798c690d566f86c0828841a422968bd37c2574e0de0bc306e18260c17e2175304ae8250c177a1e1906e585f2c14160d0b04ad82eac3fa6094506a282b92e0df0801064d85a6c14160d0b060585f2c3c3209190f748da8acf5f080105108348419e95baf8f4185ea470614baf84008786c16360a0b0f858372c14d6170b267d536be166a66511ab1556be5642095d06e1833a4b5c159af86a9906bc16a549af86a993abc16a551af9ec08860451e141af844e87d4c1a2617133bf353abe113a1f5305318218c17ba0913069956abe163a17ed05f687c241a6620fb04318bcc2f95f089d04738225c1aa60b530b898cd02c95f0c9b0b4d8282c1a161e1b0be5979cae15f0c25068a542be10020bf106b085d842de95f2f8bf887d4c2c4a17891c9455cbed65e0b3905c79db3c154a168eb597c200416521729045482ce4dd9d432f859c8370cae02652eb697c7d9441e23e0d06e1554be1aa20d80b297c5a6ccc5e42cebc97c7d4c12da1f1d0b338799c15b61edb0b4b87e5c1a6616250431942347aa1562f99fd87d4acc5f2f292de7518be3c960d4b2d17c282c1a160dcb0485948be1a3667ceb117c5fc43ea61f090518825ec10760b9706998218c3cda1e8cbc17dd3a4c4d1582f8b8b82a5c15b6083b066d831ec10f64a50bfe7d19f46c015fcfab0782694650d4fcf844385a1c3d721778b3e7c7864b79e2f56bde7c232414395bcf8400878647e524c16b9e7c22743ea675ed233e9d3a41a6615f10631836ec1776087b056d87b6c10761f07054382a5c3d720b533a5a8d2ac2ef15ecf8ffa9dc5add9f0c8533678a91aed9f338118a491d3acd9f175306e585f2c14160d0b055585a6c7c0e0bf8b167d133c3be142cf864d85a6c14160d0b0f0d85f2c12ba16e90f0c5133eb3e217f0bc67c5fc460ae16d10f845233e10021e191d95857a2c19f0aa527ad834542be23b3104a353d3ec92e0ddb0bdd8225c992d474f840085ca43e522e06b5a7c2ca42e520a18b9a7c224cdec1534f840082fc42ea616810f4083644172217910fc8878242f6e177704049193c14e6087306398370ccbb60c9b24888282cc7220b6b0fb585ef45ad1464fa1278c16af49f1f53233e9c0448d0e0d330bdd879b4b941424f864d82a6c2d36099b05058782c1a161f0b0555827ac3c3608db05cd8312c2f961e6b052d82e2c12ba1ebd04a19ae3cf71e09b723c7c20a412e17b8f8b3892e3ccd2d6b8f8b9285fe2971f16773047829dc911e1fb121478283cd11e0cf730c78376c110e0d870b5c8786419d21769063b82a943c09618f8bf887d4c2cf6177b04b38265c1a661e6d058e85bb42fda09730f84831942da220fb1e9487e22851f089337b08376c12321e190674836a418ee0877055287ce4650d688f8b5185e4a911f16f70f7682f541299608f8fa9826e4afee0a0f3a878d404bfae0ddb0b3d8265c10ae62d70699857c4104a087b3fc8820ec11260a972846879b4cf19750fa60785bdccf1a1ed506e88798c129a0d350b7683654e41e09f104d89583c1bb64e0f8b9382a9cd81d560f8bf887d4c2cf6096704cb87c2440d20b1cb907c36ec17760adb0f6d82c9c194e6c0f8f0682e32981f0c010bf887ec411267f9123c89bd8413e20ddb056887b442cf6) (ReplayFast.packedGroup 6 0x1f78d0e0c239c112e5496c0e0c2574897e087d169477b0610021e910b48859046851cec18535825ac1ad60a0b058587c2c1816b640d360c3004113a1f13044982f742d7a0ab50650858d3558317f52b9f72b06128e096715a885c742fe21f533a3f8bf4419e629fac160c25048c7dfcc18f258352c14160d0b06e5948bb59830bf1058482fd47181f4c1845982b936983080105f885a2c10961e910b48823c43ee20c890b20830843c922be0d460c326c13360a0b0f8582e2d3001d0c185fa8244447621690d060c5c743cda3018c060c786412320ae90b74953533e831fb1044994324ed426268c7a0c326c2d360a0b06858302c3c3617cb17d171d061b0a088ec3a0c5fc41a2a20fb0f8485fb43d91eb41844e8224ce69e095306a9859f4de1a0dcd0b5c8798c2c19c34186508310306830d2572a07f50610021e4b06a58282c1a160dcb05358242ccca2bf8106c0755061126914139a7795063ed23492d2a0dd77c1001c541848c9fefc3c31f941bcff8345372831e510478765063f120d750b6887d535283164504f87250642ae0c40c4a0d415c12ba0d43056a8f0c3228309530ef49d9bb4283089d3e578344ca9be0c7d37b077906113a0bed068985b341aa6167d37b07d9062da21f88db20c292c1056607ecb20cd95c2ffde641859a9077cd601c641860082274158269330faa76906782220b11ea87a90610620d550bc672906141e0dad04db7c9063ed227f2d920c2004175217a91d40789062be674171c548326c1536169b05058782c1a160c0b0bcd82e6c18960a5b04298dca418a5e4418562836a412322a8d04cc7e106104a670cdc20c58943f11d8418bfd8241de701e841bc9787c235083080104258292c14160b0b06058786c3f960d81048c878642f526816dfc0c77d49021df81840082fc419ca311904ad82d6c2eb60a0b068587c2c1096090b05a5823c597021f70ddc0c5fc43ea6172d17a37ae0618823b01049d72e0616a2095110047ce062e3217d8d9c0c302c2e160a0b0f858372c163609190f0c821a45eaddd818bf887d4c2cf60967156082eb42f5a0d1cdac0c7d4c2be226a906dd85eec17da0adb06ed834cc18f647f6ccc0e060543020dcb05e58282c3c16b1818f0d87cac12ba08690bdc686063c320ae927c6606061816170b050587c2c1b960c9b058d8a94c12318e818b3687c742cce0adb0bb395bfbcd031f3d06b469a066352c681b2ba9233b0d0323b11b08b68047a55da818f258352c16960a0b068587c2c19360d1b0bad8935b25031e1b04ad8e35b450315f37e4070a063c820a2106c07f206170abc81ce408c6a521019c818f258352c16960a0b068587c2c1b960c9b068d85d6d8901a48184818b64b8903311906e182f0c706621d2ec40c326c13360a0b0f858792c171631a94c006c207060209f34840c20050a0229335d0087a442d229d010f0882845e80223a343808350c71ae095d16a985a6c1b020d0b0be58fca30e03080106e195c042d360d810685879044591cb018f08b600316030bf10ba98370c17860a990f4c85a64620e0ae4c180e14045266ba017b00a740612b60d5b05ad8282c3c160d0b04658372c3d96090b068d88e8ca0fd8501f0808c46412b60b5b0bad8282c1a161f0b0b458242c16961e91530085a43c2037f9f0f4885a45bc0223a32dd79e9bbbc030d1b058d8342c3e160d4b0b85a9803ec03311969006d8062dd22d52eb00c20043c320a2127c66980610020bf10570833844d65ba018b48b680617e234c10608bd0044746246319e48e3041611d201840082fc4ff3e1e910b48878441422f40111d1912941b0238c10f208874c1611f401840082fc41a360b1b068587c2c1a96170b05848e3041b01d801867088b4b30031e910b4882b8419c221b2c400db7fc1001f0018bf887d4c10660d6d3de782c734003089d0fa98298c10c63b74afffc7fd4ac2e567f20ff8376c138e7afea3ffc7d4c16a60d5304318d9a297ff17f10fa982fb42fda0d330f848218c7a4d6dff8b8a87c541a021f010bce9b3fa8bff09550f465e7fe3ea617f30ef9834ca93ff1f1d1f4882dd2a3ff0ddb069d90bfa83ff09db1f648376c2cf6099728ab8ad42adff0a5515c59ad828dff0c4531675ebfe1802089d06da826d42caa1e55354b82f7285ff0c010b3082e0414c16cff8bfe953fa99ff178506968f122a9ff68ff18d48792c14160a6b069a5a3fe1a6a0a6b0b35879ac1ad67c0105058782c1a161f0b0f2585b2c12b60ccb0f958262c1756169b04158c4643d22169105e182fc42ea628f10ba1878443fa60b0905e285ccc13060c89375f8f54c15ca09190af482be43f721668a73fc5fc42cf66adeab3fc59ec12ce09973b4f8ad42b4ff17fd15a48e74a94ff17530bfe8e74c14d631273e005f1fe3ea6096704cb8bbaa98ff0ddb3e575d1feac5e2fd0aa3fc24a453264096a23fc599c12ce0adb06ed831ec2f76673ea83fdaefc1231607f8f0c996fc12317fbf8fd49305abf7f0cdb04ed87f6c15b60ddb041d85c5c132e0ae72edf5aefe10021e9136ed979cc919e1e41064e859a2bb7f4fe7268882d4c9d5e41af299f596fe10021f710478878841a820d80a4dfdad3c100171bf840082ca42e52082f152382ce4997d6ebf864285a142bd274beab5fc20bc2be646bf859c932fc2c315abf8b2282914108a160f04c782e3c1672161906e58be1c17954cbf85c2887eae97f16690b0c552fe1b76097b339f512fe10020c0b0f0d958fad17f0a6b0f35825ac14160d0b05858786c2d36165b04ae8bfc41b85573f8b9c98d5ace7f0aad3eaf51cfe2fe21f530fa2823141a294b3f8f368218c2f19533f8bf8859ec3ff60b0704a385e9c14ce0967060b944fcd27e1f0904d28bc3ad27f17f10b848309497f5513f8fa997f3c163a083306d29c2bc15d94e3f849382034c92d563f84ae837541b01463f8b1083602f47f15f3282b9767cb1c14a3f840082fc4807e1e010b8082024a6ae6657276f99d7cc07e0a0b064882d9419160dcb34cf824642d3216e0b01fd9d7c2d21))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e19754882573fb23a591054e836747152c091064d8266c12321e19050587c2c18160b8b545069647892209190f0cbe646100217536648a06056522ea9104ae8786c12360d1b05058782c1a16084b06d587eac14d60c9b0f6582d6c17868691069a8348575220d8106a085d0c12e21fd30f7cbd3030d2308017d48c5d0418a9ba91840083484118615e8f548c2004187a1e3d06348d58cb4fdb291840090cbc1b867c01064da3d04141616cb0f0d857a412ba0d210f1e834d39923080105de821f43dd257013e00834d42e820d80e248c372c693e17cafc48f0244107a1775069a662461816570116a9b224614160bbd1a947c24618160a0b06e58326c3c3238a95b00702461b9617cb05058342c3c36169b1c54825735e2317530fe18208c14460dd305e985a74173a0cd30696824b42c5a0bff0f5f821fc101617f50414a18442eb2dd116988c2914108a1def058f9afbd1a22daa11794a8603ba23ba11045787ce5b222f5114688fb8841815f511ed508342c2f966ddb0f4582e2c3c161f0b044d8266df441d9118400ab845b5420d0b05658272c2f9609190f0c9233c2ed215e90b458362c14020a0b0585826ac2f568fe0d708c302c2c160a0b0f0585a2c1b961ecb155887864142215e8c308c79bc47c23ac0dd08dafbd51821def05e182cfc15067c1ec508c200417e2bfe106ed8221c2d0e08973e57bff8550220b1f0f5c877bc15d2d01106c08582c12161e0b068585aac1a9620f15c08879c43ca244ccdc08c25c43f7209310b628f3035023089d0f3185f15e0233d510f9e93f3ba02309a90fd4877bc3cc64e30e008c2ba416626aa0fff0c2a94f2ddbfe18b3d8265c10ae095725ff9537cbf9d8fe18400836042cd20ae904dc82c7c154a08931ec3bd783f7c30c01044e8276c2f7608c70b638271c11cea1c13088877c42be24fe76ef0831041b421eb50b5e82353bbc30c01044e82e0417821eb50bbe858d3ebc317f10b3d8251c12ce0997068a883ec198a1f090572821242fda0ca50fd99f1fb93c331a90f0c8246417eaa8a0e8f0c5fc43cda0b63058e823e42fda3348ff70c3274d36dbee18b0a9ff3bbdc316151b0085a5c132e0b97056d8376c107654beeb70c2aac12b66b8f17c069b8614160d0b05858302c2f960d8b0f0caa2841231aae185faa8a0395c317850414933fd79c2c6611d248370c17860a0b345f8786c6afdbce18bc2ad703b9c30b853d1f67387bb420bf50ba9ad3842fa6173957d06d3861672c760ea70c2a953e8194e18b2887ee3c9c3df61206fb770509c308010b48828443c22f40140708282c19360dc31c6b8350c2eb6095d0f859177c1696a760c070c200418161e4b53b077d86100209f306728c464894a095b0bad8282c3e16168b05a5aaa834ec3acc106c071d8610020bf16eb0824242e027c81059a82b54ccae535704ae8786c1a360a0b06858326c2ed60dc305da85dd4947ddd61f4b0baf05ecc28941732082d9414d61e6b05058342c16d6098b0b4d82ed42d220dc30fba8350d52c1e9618bb2b698352c3080175e0946bdecc2e64104aea250414d60d6b05b28321414161f0b49e085b2c10560a010634857a42c31f6618f0d92ebc14160b656330799863d5e34094010719862d160a6b0b9aa1a841669da618f79827cc19ca92616530c5d4c526686810fe9a14053a019261840082fc418124baf4c30a918414160c0b6250b81842f96082b068587c2c13160d6b0f48825042e69a461864585a2c1b960a6b0f48999442dc198619ac9b818418160a0b06e5829ac12320b350bd4a0703c0c308016250836042f96082b068587c2c13160d6b12e56be862ea609030681877dcce81b7a18af98aafbaf430c0106e8859b413e21f2106208855dd4821f41066082b043c1a176324ff87ec4416217c5130064e86136216a50f0268e8617c2fda0e1d0c256cb45e0b5afed0c2db4184a1f88eed0c5d4c3f86082305118374c17a61ff70b4e82e7419a61739595082d942eca166505fa832141002dbc15f50ab88414160c0b0b65b6a8514420d0b050085f2c3cd6a5410b9a6fa876d420c0b050585a2c14d61e910b48afe059601b6a1ed50a7f041a160a0b0f3585a2dbf8186a1840087a4505821690ed50c200413160d4b5550c5a4414220d8116feab3036543eb21785082fd58542fd4118d470a8789420dcb05e585f2c10560a0b0f058342c3e16089b04c585a6c1ad6521f4c008360c1385c4a18400824643c32a8a104c58342c3cd64daed450c20043d22c2810b487c28610020bf106058582c12160a0b0f058342c2d1608cb06e587b2c2d560d4b048c87864635217f50f4885a443c820a210b348bd4db00215e90f24835242ff1eb21840082fc413726bef4a908302c12160a0b068585a2c1b96172b06a587864635217f50f4885a441442d5210fdc83224fbe9d5218b629f7d32a430bf10bfaaf88412ca0ce540908372c179617cb05058782c1a161f2b04c585ee43f721e910b4887ea4191221b2c090d3e3534420800df10e388463521e4b7710c282d5c431f1b064dbe8831c434baf5d1092134179617cb7310c782c1a16089b0b4dbe8861b060bc2dd10c200414028a20cd10c7865ac020d2118d885a431443080106c0886ac17860d83044d8782c3d1631d2c110c30041882208105d8822843c09ec218b2287e14188a0bff058f877bc3f26085b0b2d8282c16160c0b0fe5a860370430c0b04858cf8c14160d0b04988212c1a96b9411e6074086bffe1ff5601078087390231a9584070086ac2e4fe6c010c7abc608609110f6c77f068fbe1e90cfe0c200418569801058c87a2c13161e0b0685858ac3cd617355fc091f7c1b02174104cc76f0651e2091119387af061816170b050587c2c14d60c9b058d9f013278308014ee08360414d60a110b6a8282cddbdddc1ed408c6a33b8347df20ef82cd43d220ad51f5885a2b6b83169b04cd8342c3e160c4b05c5be7030b83928106e17e7063ee2dec10478767061002b3811d598a74b538317f10be283454134a0aa50f8487ae43fa2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb68d104c30042fe21f53058ea8ec43cce3b110f6d87c24184e0ca70b0b894ac18820d550bda835d42f1a0ab30bc187d8b70131ecf04efa6fc43bfde80994b89614de0121ecf4df87c026180217f10f8ca3fc4163a1e670f6d82dec140ee4710f8487b242e420c410fa08c7431fe317f10fa985fb417da1f09069982f85c8e21f8304ac87dec2fb61e06cdf8c580c2e6e0bf70fcf827fd50a1f3f1c178a77c5a3e216030b9b82fdc3d9e1f9f04ef827fc5f62166ecef8c5f0c196e080f0be78297c2fbe1eff17d8825bb2be317f106bd8599de3e1c5f18bf8836ec177617bb056d87b6c1bb60c7b05bd8259de3e3e471109482c73a3e30c010bf8adbc57de20b1d0bf6ab3c43e11bef18bf88799c12ce1edb06ed82dec2f76e47162d86dbc6180217f10460833c42da21f090bf682c742cce1e67056d87b6c19b616a70fcb83104194217210f66a91c441220a8d179860bc6180217f17c7885fb43e1216d15678f91c41af60b7b0bbd82b6c3db60ddb066d82eec154eb7b104f87e3c6180217f1058e8599c3cce0967056d87b6c1bb60cdb067d82dec2f76e4710f84836c4134a252b357777dc610020bf11499a01441b220b910bc8878042e0208090507828b43c5a16f7067b859b5e6e28371062287e1414eed7310b3b7cdc618ee329151b8821ddc6e35baf2dcf68dc6113216e13fab60dc61802b971053d859ed80e21edb06ed823041ba2098704ed8221c14ee16b97f70a5cc42cee0aa541106e5c62fe2ae710b7685fb43e1216d1773887ce4184aa3a14bd882dec14ee1edb7f7082eed2e6209f10fd8859dbdce3ac51043b6b9c6113a0b1d0b338799c12ce0b67056d87b6c1bb6083b066d85cec2ece0b7b054385eec168eac710bf287ce410ee5baf35cfa64c412321ebd04d4836a417ba0a7706e885d8c11f1ac718bf8a21c588e2a471068a826943e12e4718b68a8e8348e30c256ed8711c610ee5baf4c989ae7c3c3217690b74b6104154a1676c438c30042e420c4104e8b81c320e30db10f88781c63e220db104f8701c618020c7b0b3d82b6c1bb60dbb04538599c13b609f1058eadec62f62174d64a065ec62fe21f530bf682fb43e127fb906bd82dec2ef60adb0f6d8376c3e0e16970f2385a1c1a660b6354e068ec6180217f105f0837846a561f08eed8c289441219db1999482c73db6317f10fa9820cc3cda7c7f0bf687c242c4af640f2d8c26c46652098ce2d8d9f8413e185b18b3d8259c132ebb80ecd8c22743ea616c30b938269c13ce089706a982cf4180608dd0b3e83734179a160d05f68218c111a3928f758fdac412a617ed2fb08225bed6317f104a985c5c112e0adb06ed831ec2d2e09670f84aee043e3a096d0b5f6aac6e0224686e558c2bf417fa16530bff6cac62fe20897054b8e95c1bb6083b04b3821ec6dcdbcb1860085fc419b60c7b34cb6b2c6180209db0bdd8310413a21ef0ea58d037d09c194b19598834cbc963080105f8ab8c41b220b910bc8824243bee1ff70f0085c0410120a095858c5fd45266c0b104dba49457e61c0b1a3c7a02c61096349f06256fcc62ce2e3310b2287e14188a0a0f0b3b829dc3c5ad731ff70a5cc6f90278df49988257581221e1b048c8282c1b520c8b064d8370d28a216e1069a85dd419219331b3709c383c663175339fb9f20532620d43056a8370c1a6a0c9b054d8282c3c160b6b050d8256c10d67d6f046987ffc176a0c555e2887f343bd999318ba98257581221e1b068d8246414160d0b046585cac19360b5b05e19f5bc2e6608b304c18971c2cd1ae3185f885d4dff22e2d104a283514168a17450bcf8317c181216090b698274c121e92515b6885fd564629c5162186c8c6b5be1e5f2aee828b4133e7011234385eec1bb6092704b39925c2d86e661040687ce42cda162f058e96ebc2dda589ee218c7ffc1b26bfd105058372c3f560a6b0f8d8326c123295d105e1830f412361e0b0b0dbff443bdacc50ffe8edd441001bfd186758286c3c3695d105e585f2c3f96082b0f058342c16161f0b054585bac1036089b04c585a6c2fd60d6b05e18370c10021fff7ae887e34165a0a0d0ef68350c14dacc517c4896ebc107a1fdd064885c342c8216e0fae8c267c1a860cd515a9657463ea65e7333e78786412322fa30bb785fbc2ed209a90f5782a946a020ddb0b3d8265cc5ae15f106dd82eec15b61edb0f4382a1c2e0a08930589975341a660dd17c206db462c8a1f850622b9b463cbe17ef0bb7ace05018264af06e58282c155617f506e1b4b4581220aa34cc074b46cdc20bbd05fc78b462ea6d6510fe18208c14460dd30b4e82e7419a6088f4928877d4100288d10b2287e14188a0bff058f877bc2f26085b0b2d8282c16160c0b0fe5b150311a3e15106c9820058aa2e55106858272c2f960c6b0f3582fac1a361e19048cbf5442eb2e751043fadd463f9a0cd57d48834d3cea317f10fff87e34165a090d41a8827942fca1f3904579afbcc7de1def058f857a53e8208210b848222447058351bc0db3543faa308010f378b1c447c209110f20832439aa3d4e1058f98fbc15d208af462892133caa30d4b18d4b6a838aa30c0b04858282c1a16168b06e587c6c19360d4b048c82f0c63521e910b4c8360bc2a30bff0bc98216c14b6165b05058342c16160c0b0f258262c3f961e19412882463aca38051054e836747152c091064d82a6c13360a0b0f0587c2c18161e4b0b658332c17161df56128649461016bee16f709a24b84a323215340609466352a8a0fe28c59042e19bc5186a19106c9a799c5186059fc5d0301ac51add795a7b98a3569f06c1631462f8a782f30678344ce79d9451840082f0c1b8685c1041e8350c1416c0910fd5bea441231a8518efaa8a0390a317f10b3d87fec160e09470bd38259c182e7c1b0f846014617eabc80ffc8ebc4417e2175353c8825141a8a8f90e7c8c2a95aa818f918bfa820a415ca0dab05d5a9b842f55a79185fa824b5fb22741755c8883c4da5ec8910f256ae47030220f10f258352c43a60a0b06858372c1a36) (ReplayFast.packedGroup 6 0xa769f5b48791412ee084f054f8217d36d3165f72707ada63c6ae3690b0182fdc3d9e1f9f04ef827fdc9c1e369d394820056ad217150f8a82ddc113e9d698f6fbb5a617be0d010f8087a742f3a54fedab4fc5a539c285695cb487f3c3fbec668c2b4c273c1bbec668dcb4f25a552d2c6690bdbb938352d317777270725a6189e0c9f6d347c5a6113a1f530be18588c1246080f052f87bfc18fee6690bff859146cae1f170f6d8329c3d1a0d95066a9f2041a69e669851682e156f41c669ed34a73830cd316f705168283b74d3568705ff769a610020c010ba9b41a43f86082305118374c17a61ff70b4e82e7419a6568705ff85915f9521def0b429afbc115e99c946e48376c13b617bb0b9382a9c3c1ad9c906208208482da88690f90aa5042ca2d7c8c434e23443be209654a70741a610020bf150d4b2ea41b220b910bc8824243bee1e010b80820242dee0a2d066a9f204141e39d30b22bf2a414ee168572589cfdc62320c5504ad8282c3f55cba9c054a4ea5ad52d0a90b22a50a327539da94a14a8a0452e21f396fb096b7c3e0ae2d0ced4c2fc42ea616457e54a67251b920ddb0bdd85c9c154e30570ef887834dfd2165104e8b37243f662081059197f55c96209f304b2833952712ca60d0d4fbca58152d6a90b7b821dc145a0a0f7e54829dc2d0a0da905629b25c468dd6a985f885d4d0152d0a904a282d142e8a0c090b17a50a5f952176f0b42836a5c8820919067082f2c3c16178b0f95823441771fca98fa9837448c3e1e6348548376c2ef60a6704b38265c10ae0b1d5454939fc1a661fc50fc485dcc10ea09531488901e351530825780096c8552821fb53907742a72b92e020c854c5c9c154e1e0d06c6702a61132a328c054c5d4c12060d03058185f4d5a51ef298f82859152852e7296b94adca6cd0e15feeb94e8e2413e6df70f394c77dd3711a72984008260416521729048082674169e1619066a82f2c10561e0b0f85821ac1ad60c551ce968ca739c217537c948240c1a060b030be9877dd5a5317bf04e1833541936099b050587c2c3ed60b8b320899a2d01c1f929840082fc4113aa62906c8824242e0216f7051683354f9020a0f1ce9a67241b2a8dc906ed85c9c154e08e70f0687a3416461e630531829dc17ba16850f5ea00a34c539229066d8276c15b60ddb0bcba372416660a254ce48bcc528520b6313c5a8e232453b42905b285d942d0af4294ce4a37256b920ddb0bb785c9c154e1e6370e47d0a72852d4b0da14e90a56b9294298f2f828b4133da4298600a67251b920ddb0bdd85c9c154e1e0d6ce4b372418820b230f3187c853b92165104f8680a6166e08b7256f600a61002175343e48288c1ba60bd30ffb85a7419a61def20b6b5f263f72087904b287ea58aa20d80c3e4c200417e293c90bc8824243bee1e01254ba64c43de609f304b29c22b279317534ee48240c1a0617d311298270c7c1a31a8cee4c2fc42ea6d3895ae4737268bfe3d50c6e4c5dedc8e24e7edae4cdec54b9295c985b285d95a961a5c99499a720463529d01188ca0143b39309d110ab66726144a0863179885e5c10ae0adb06ed82c9c154ee1c99ea8878348bfdc1c98fc6b17c53b120c7b0b3d825ec15b60ddb041d824ec114e16670b8b85e5c13b608e705cb87c74163a15f50ffa82fb59a920b3958a485d4c3ea6a4c97264829742f861fc3041182f4c116e1ff70fef834cc8d0e17fd05128bcc410c61f057610a8d2417fde4c9e464b432349931f53052785f3c8d0e0d330bfe87c142c8a0b337624723263ea617df069982ccd2891d0c98600822743ea6d749054a826543fae1777064f8377c107e1e8d069985ff410c6a281051f75d262ea61f53234387c1417ca16450622ab4242ffa0d3305998bcc41646c3490be982cdc3bee15ff57d0a8d262be6e2d0e1a4d2b7dd6121ef30af98259419ca708b0f2fb29839a93089d0fa9bf6241672b149672485f0c2c461e23065b8203c2f9e0a5f0bef87bfc666ecab10b78a8a052c81b1498fff8580c2e6e0bf70f6787e7c13be09ff0bfeb75854502df6126d982cb39c93089d0ba987d4c1a660b3305128bcc410c60b2304b182d8c2ffa0bdd13c587af5d8929c49052e8374c17a608b70ffb85a7417fe15f34124dff758aa20a5b0685b9543389394497c247b1262d9e099d24df820bc179617cb0af9b9883289308010b8a87c54113e1edf253f7e1262ea6af8904818340c2fa60b370efb82a742bfe09c30af9a41261936099b60488282c3e161e19048c8302c3c960b8b41286be2695beb4e14dc482fc42ea68b8951c485944128a0d4505a28797d80e215f35b6866e2617e209090507857cdbee18b8985f885d4d4712d38984a2a4e26168a4fcb0bb768e27bee21ef341c4c339594c1fd89860085e0410820c60cec4c30042fe2089d4af882b6c19b60cfb0bfd82f1c2d4e17670b4b8595d8d120b15054a85a54132a1fd70bbb8293c193e0ddf0fefbda25dd12098d065382a9c3db60ddb0f3385dede3e1ee898bf8833c42da221290f667da262e72a6890b22828fc2ffaa850d344d3f842fe1c689860085fc4113a1f53428491bfc8d0e1f05060a87b9417ca16450fc2ab42596120b1d0f338259c3db60ddb05bd87bec140e0c270fcbb91c43e120db10f6487bc55962165104e887a842e220b390f6683234151a2f312ca1b82243e060c8305ae82da42cb1e089844e87d4d3a1217b5069985ff4b0a64b8714b882f742be617830f3a857d58e124b5b0b4787995b781c7098ba9bac2412060d030be982cdc8f25eb09a56fb92c569c1cb09860085fc42fda1f090b68b91c43de2177b0bd885d341bb60c4105538855b3a131ff5228ba3a035a1317c3065b8203c2f9e0a5f0bef87bfc2ffe0b3905feaab830a130b3979f8830543dca0be50b22831143f0a16f1057885ff57012ee090be1832dc101e17cf052f85f7c3dfea8510bff7b826180217f10fa9ba025441217ed05f687c241a660be1723887e0c2ef61f7b047d8376c2fb6083b04fd82a9c3c0e0a5705ac98cf41982)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166d06e585f2c163a0a0b068592ffc12b6169b05418eae30d73082f19808793c1796166d48ec8782dddb20a8f0b158c01b6573080146cc87e355eb2ed390b7987794102a16151b0085a5c3d2e0997056d87b6c1bb60dbb04c38276c110e17fd5e9c89e2c2d72dd39705c82ca4115216cf0417926fc131eeed905e589e6c5335e0b98ba9bdce5de720bd30ffb85a7419a6824905ff7bce610020bf17d9cb8ce5c9c1f7398ba987e742fa61df7054e8367413dea539048f7ece61b220b910bc8824243c02170104048283c14ee16777f709fe7d2e61e33985f885d4c128a0d4505a2b9b437a730dd1609c774e63f62a13941107b4e6100217fd429c859b523b2b63967ec87c14188adc38d29cfc2458122a180c29cc793c2ea6ae390fce8240c1a0617d30efb82a741b3a15ff04e1857cc170a9048d09cc274413e1c139860085eec13e21f210fd8b27a419822600d71cc23dc167e169f514087cfb6c73166d48ec820042ffac7d9058e8599c3cce096706b382b6c3db60ddb0bed8336c18f60b2705bd8329c17ce17bb0693b3f65c872278b6e1cfc765a87208a90417bbb64151e098f04519afbba8739ce17394b20e3c8730c010bf883745af4209f106d887c843e12c9e90fe28efd390731753681cb27642da6d728e81cc2fc42ea61fff6b948582413a61e5f0bb7858bc3bda0da910638286b9fb31753062e8240c1a0617d30efb85cbdb10209c2e3ecc30042fe217530fa985bb42fda0bed596c8376c13b617bb0553a7b642da209d106e887c241882278b04bd8208410760b97069982ccde3b2c9d9062e8240c1a0617030be9877dc44a609ef0b978270c3cca0bc906d48fdab93b3eed968eca7383e3b317530fe1b2363a3b3e72970ec647661132c1c8f0ecea365ae521e5f0bb7858bc2be60aa32c4f67b675ab20c00f76cc200416520bb70fc782f3c105e33010af982e141b9617cb76248282c1a161e4b04c582eac2d3631a90b48a2c043d21b2d98bf887d4c2cf6177b04b38265c10ae567f68f887c241a6620fb0599bb6c43ec20a752d9082c8c16c608010bfe89e2d21b2c8d9546c87ca4131ee44176246a367a1b29ce0e46cc5d4c14461def35f7822bba1b3e729406c643662ea6170304f7b91042e5d80d985f885d4d47120b450bb79afbc2c5daf598fa98202c2c8a86590b36ad5642fda0bed45ac8376c2cf6177b04cb8215d0b624bff0699829d5db618b59860085fc43ea617bb05538225cf95e8059069982e5c1076097b0f8485b455ab309f10ba687c8442aec9e8daacc7d4c163a16670f338259c15b61edb06ed831ec19f61697065382f9c3f2e08973e57b47c5b482c15906998344d2f31c159860085fc4113a08632d908f54412a6cdc91e9385b942e7a1f4d0f8487b24967e172104e8b27a30cb30c010bf8822743ea6cf996e0c8376c13b60aa7044b9f2bdb0b2b8590699879b410c60b1d1ea88599c3cce173d056d87b6c967e0c7b067d87e5c2da209d128c8942343e12c9e90b729dfdb70b316c3784c761662fe21f530b6185fb500b20d330b4b82e5c15b6083b0f13825ec101ae840c02cc22743cda08631ea88254c2e7a0b4d0f4673e663ea60833068982fb52e329799860085fc4113a09a7044b9f2bdbc826f6104a9831f42cfa0a8d044682f34163a0db10f908599c3ccec9e9056d87b6c3e820c7b192382dec3e1216e50fc4636674b3295990405b5667d5d21e4ecaccc20bc2be6cae8d2ccee6642c2a16457574a3ba3733399990405bd3a3333317f10fa985b0dd5d28ee96a8cbd265d53208336f4c8376d5d3216d10f84a2c6418f5de998bf8859ec12ce9db0d74cc3004137617bb0b9382a9c112e09f10f0687c85f832d6e964f48fdd43d4a0ac14e0c7aa661802f5e93e3f833c43e420ddb64f4826ec2e4e0aa70560bc7a5f8321e0d259fa80043e26098d4e0c825b47c51f499860085fc43ea616c37b8c833c43e421f4964f482b0561327c7f06ed82a9c967e0d33784ce2c642d2db0998b61a2c64113a0b270bb385a5c2cae1e0d6e0c8376c154e08972707b5ba49d5e206cfb8cf9c655282d7198bdda5c661bb6dc18f38cc30042d8609d106e8b27a411421721498c82e943d920cfb458cc2b6c3c4e1667040685c7326331f533e3f8376c110e0d87058b8225c2d7293a15a8c8218c2d1a0d331a8882c736a3374b511f375466180217f10fa985b0d5c321fed0b6482325b8320ddb0bdd8221c1b0e0b17044b827c413a20dd164f485ae411421e05112b8218c2d1a0d33510c85a5b5c3317f1044e87d4c2d86d419067985dcdb8320ddb04dd85eec112e6f6106a98254c3cfa1e631a43bf06413e216d10b4687c2418f6a219856d8789c2cce2f90fe0cc30043e420a70ee0cc5b0c9c7d9c19844e826ec112e4e0f37b0829c49cde0d52ea0cc30043ea6dbe94ff4aa5043e42c9e90560bc7a410c60d330b4b87a5c132e0b97056d87b6c1bb6083b045387aec2e4e097b053887835b5d19fe98fa9836ec177617bb056d87b6c1bb60b270b4b8329cc92e1e0d06998587410c60d8cedf4c5fc4113a16d104e8837443e120c7b0b3d825ec15b60ddb041d832ec2e8e08a70b8b85c9c172e47ff0f06988bc2e7a1754faf4c5fc43ea6d9e90f84831ec12f60adb041d8599c172e2eeaecf4c25b42da20b1d1e73827c393d30c0175c083183e3d30c010bf887d4c3e820ac127078376c2cf6177b04cb9925cf8fe1f0906998587570818ee98f1fb13a43e7db6e98efea7383add3089d0531924cc1719a6e98b0182fdc3d9e1f9f04ffaaba3b5d317f10678b96c3d5d3166d7c746aba62ffae4e0e574c2005b9d2f4e9059485ca43f1e16cf05e782d3c105e1dfd051691afbb9d30bdf046f830fc3bfa0a2d05c290a1be9d317fd4e70a50a50cd2ba695b94b938389d31dfd0516a7383f1d317fd60746e3a64a861e1b068d8282c1a16168b06a58c6a5c1d21690e874c7fd4738a0ab4f074cb7f41422f400e074e80a59ed21ef70fa78367c15be1e7f06bfb93839ed3a76905ab8335c17ae08370f9b82addc9c1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xafc5844e87e8ca11a0b53062b87cf52f8b17db0f0382d634f8b17f10fa9834cc2d2e0d9705cb82b6c2fb6083b04138599c3f8e097b0f84ad1150389e3c5d6bcb19042c1ac6856f20a77143c8ae4e0cee2fa115db8b080105f885fc42d86834505c885e442cee0c85536285a5c1b2e0b97056d85f6c107608270f138599c2f2e1fc704bd87c25688a0a77676282035038b0b6d4a2282c737d8b16c3040685ed4ba7a0b6d06ba73b16113a176d0b129423417ba171371628354b4d8b1f532cd7834cc1666c345053bb8b14144a1eb3043b8254c1b520ae3048c8dc25adc1e2c58bf8b3d143e12176d047b85fc4113ad8c506ae834f4a11a6f610bcb87e5c18ae0adb0f6d85f6c178e1e670b13b11141639d8c5844e87d4c17ba3d510b89859f416460ab306e69afbc19e2087751d082f841af61f7b056d85f6c178e162719c173d161802089d0fa985b0c18f61e7b056d85f6c104e1e270bcb87f1c101a0d6d284682f747aa217130b3e82acc1b9a33830f9087d0593d1c345eca282273068b0bf1044e85d4c3ea6e4e104a282d14181216090b698274c2fde1e9f0642bd914b35e0d3374a285dbdb28b0c630412bc043d28b1fff40608372c17960a0b0f0582dac3ed60ceb050d8786c10360a0d0ef687ffdfaf20a6d269eabc142f2af704fb22c5fc4113a16c30b4b8365c172e0adb0bed820ec104e1e270b3385e5c3f8e097b040687c2416da0b1d5a2285dbd288a80c10b12942341b960bcb05ee8f54414161e0b0f5e82c8d6301b445856887f15827194458bf88e92cc9a6c44599c182b342d12a940dc22c22742e26167d0b667a1163f62eb40d422eb5e48299c845ca42bd214101680455022824343bea9998d022d9e34829adf84c022e16c55eb28f857dc277e162feaad7963c2a1e150b628f858fd88376c110e0d870b938269c112eeb40e3c2fee150f0b5d4d72707ee161802089d0fa985b0d0b62344706ed82aec2f7608870b4385c9c134e08e704f38785c112e1eb90b06b79058d0a9e852f97a46142cce1e67056d87b6c2d2e0b7b0fcb966bc1a66176d28468300c7aa217130b3eb66c4c03a0cf10fa087e23230b17f10f8e85c742eda098904f8b04e4159a64d2cf42c5fc43ea6bc850f84966bc1a660c7b056d8599c3e3a0bb3754271a16180217ed06d8aa5043d9a08c161a07aa161802089d0fa987c742e3a16b31ea88254c3e7a0acd0bbcaa50411820a30de42c5fc42d2e0b97056d820ec2cce097b18947d217f10a0a0f0f2fa2213290b0d937c42b6215890b17f556bc983dbf10b7add0bfaab5e3b10b17f556bc957754501a88585eb87cdd110b17f572707c2162e7208297ce07421655829085863d859ec12f60adb06ed820ec2e2e08e705cb966bbde0b0b8514956bc1610020c0b0fb59d87bee0b080104ae8fca4179617cb04158782c1a161f0b0b758262c2d360d6b069aa8c142eea0dc304e1833943fbafc510f4868c16100216910648833942c820bc30fee85c33da0b0801064585a2c1b960c9b0b4887a443c3209190b70828842d32b24105de8270bb20b16d505088aac451920cf4e482c57cc3bfaebc165706c417e6f20d850bfe85d659f720c9b054d85a6c13360a0b0f058342c3e161e4b0b658332c2f960b8b6340658163ea60c7b053d825ec15b61edb041d8599c3cae0b97068ea850500b20d32f902f3b05698217350505885241816e060e102c2005d80a0bf0fe02c354c16a659af27578a58bd80b0b090b70879242c82478efa02c78d595f1b4058bf8830a42c521f08f202e5fe4153a0d9d0bfe820059f720c9b054d85a6c13360a0b0f058342c3e160c0b0f2585b2c199617cb05c58c6a496a2169154508288412320c850af463fe62bfe7add0af9877f4bd2997f98ba9a6be410460a2306bfab5e5d7f20bff26eeadba3d7f3089d0fa985b0c101617fd6ed094d348cfa75ed6ebcb3be56b0215f106dd82eec2f76087b056d87b6c1bb6083b063d833ec198e0b270b5387e5c124e0967054b85834101ac1f9107d82db4163a0bed06999423417ba0a7d50fcc59f41b99c1f98bf887c24c4d217ed04d2894ac2e260a350f6673be62c621fb1058f83215c5a20a65067285fe42d561eab0f058342c2c16daa0cd7cee3a5c9c1eaf98be187bfd55d1caf9f17c85f0c101e17df0f7f8fd0c12dde2f98400b33e42e2a1f150f6f82f7c135e17fd1ce98230cf801ccf9dc7cbe3e5cef21ef70efb87fdc141ead790efe8c92d39c1f8f98405b23e371f31fff0fbf833fc2bee3f430637723e610020bf10fffb9de41b220b910bc887bdc2bee1df70ffb878042e0208090504831dc2ffa5b5711d88eb0419ca0b65719879de7e6f287790f37aaba30ef317fd0fffa8de477620cff6ed0a184419ca0b6572587cde62ea61f9d04818340c45860a6ed1bcc79fc1afe3bb104377f5e62ea60b0305da775e68cfa75ed2c17966bb5af3090d7abca35e62ffaa028fabcf15e43c8a097704278217c2cbeaae8e2bce9ba56572dee14cbc6e5e6beae0da327e5665e62ea61fff42dcb2ee41b26164527a7911fc2ffa9ce1793c87f0c10460a2306e982f4c3fee169d05ce8334d34f20b2d0fc6baba5ae321df106e8877bc2d0a88690b95aa9e411559a798ef582fad54f30a0b06858302dcaa1f2798fffa3ee43f1a467d555882cb41b760bbb0bdd877ac17d617eb056d87b6c1bb60a0b068582c2c18f61f9706058256c1316169b0fe5b3ee510f21ef304f985d945f02dfb8c43cc370c17861e43054192ffc163a7a4f6f4c879b41a267227192377ee7c96209190f0c833955141cfb9d24085d4b1f73eae96b8c85b0c2be21df10b6882744b09abcb0c3dcc36ec10f60adb041d85d9c2d2e0a9724d772ee747721df70aff857cc3bfa9ce105c2ab8c3477317fd4e70b96e42ea6f5b90fe18208c3fee0bff0af982e15c2a1f5b9eadc8283dc9c1d5b98af982e15d611e5b98f2f857cc170ae4b0c2dcc2004165217290f9487e3c2d9e0bcf6acc85ff50d721645223f919f555620dbb05dd82b6c3db60c7b0fcb8793c2c32) (ReplayFast.packedGroup 6 0xce7057382b6c3db60ddb0bed820ec1b76174704138789c142e17170bcb87a9c3cae167b0be38265c3e4e1fdb4a728583419ee092d04dbaac54ebda1f096320883eddcaa0bed0b0e834cca11aef65059182acc18c6bec5053b821dd3cab168535f77b956163a560f0bb68344cc9a6095306a98598d708ae764d32af8d941bb608bb0b3d85dec15f609470be38289c124e096704cb8215c12ae93150b8b87c5c152e0adb0f6d820ec19b60cc7059385a9c2ece1efb05438329c10f617fd622a791564a862eb10b45711574052e855054f8217c8e7e1e3979127a15616728b1505f885d4d4b2a094505a28227c2f3e0c5f06048582539c21f530b4fb9e542c1a1e9f04968243d4e2a8895069982c8db229e795860085fc43ea6166d744a93f7c163a88950b1785fb417da4bff048787c241a660db3053a8361410521f891ac9859442fa21fd15420bb4141882176f23c78282c1042d9c10fc585ac34b2b08015cca85c543e2a9d68dccac200539c28e95054eb3ee419360a9b0b4d8266c14161e0b068587c2c3c960ccb0be582e2c63522dfd0b4892d44144280e0c74ac5d4dc9c21fc3514a8223c125a0d850f5fb70643ea6e8950b3693f7c163af1d905f692ffdd4820d3306d982e0c1ad2d1e0d14ac5fc4113a1f530b38ab5e42c1aab150f8499235112aa715069987e8c18c60bdd0ef7ae2542d0a519151d0b2363712b0c0154a09155479b5e8958fa9859b410c6277ac44ac30042fe2089d0fa9859c55af2160d538a834cc1ada0b1d0bf687c2441f63d2705c1829d417ba1f890668946448aaa0c40d38ac344c17dabb650b6682734163a2811061aa41c3562bc68506d8857c3162b0d770fbb85fdc181e9364c98ae35e5ba2a0d770fbb85fdc181e17fd49b27745617e217537e0a87914128a0b45044f85e7c18be94e5059c85ff43d3e9ce10496af854121dd9158bf887d4c3d6616b3063182c742ede17ed0b429afbc9f961f090b1785944ba7a1f88df0ac5fc43ea6e8150bf887d4c1646648d550a834cc2d660c63058e85dbc2fda168535f793f2c3e12162f0b28a8e83542b17f1044e8344c17daa0e506a982c7450220b3d044883325c1c9fc15d60a82a7c10be0b390bfebc893582b94e50bfe85fc42ea61f53059cbb7954dca0a5d0fe187afd39c2092d0447b0055d02b095377b28344c78220d331e9387c242fda0b1d06b699233802b0c010bf8822743ea616c341f2834cc3f460ab30f5985acc18c60b1d0ef785fb42d0a17b50f84b2364ba7a1f89066882035b2821747056d8336c164e16a70bb39464418824d5505ee60f96113a0d1306a982cf59ecae764f6f2c5d4c3ea6085d068182c0c153acfb9064d82a6c2d36099b05058782c1a161f0b06058792c3ed60ccb0be582e2d6dcaa1e50699a8395e6f1a1e5840087d4c2d660c63058e827bc2dda1685048c85bd411ea1fa9231f6db9612a608934b72c247c190a403cd372c5fc43ea6e4e149728254ddeca0d131e08834cc7a4e1f090bf682c741ada0d5ec972c5fc4113a1f535a72834cc1a260bed06a982c74167ae765159882e946c261f08da72c7d4c1066c8c8ca72c22743ea6e8e506999f1fc10c64bff23ff834f5dec9e8e5844e8344c17da0d5304a9b7a64167a0ba57072cacc5cec9a0e5844e8344ca9be0d5304a9831f4167ae764f7b2c2d4ce96ae764e7b2c5fc417da2b31058e82e94a91a1f08f3b2c22742d860bdd17638300bf6cb173915586ed9618020d1305f685b34139a0da1051a62d961aa60b530b898344d400193658b9cb9383c6cb09db069d85eec110e0d87046385c9c154e09a704738785c112e0b390bfea5593aacb08a106206559740520c010bf882275bcca08510628829441aee1f770bfb8303d52820db706c2bf99415ee7caf6b7482f742e26a1f8ff32c24b5bf0266deef32c20055a4a42ff79d2b44942ea6f2254e70a89943f860823051182f4c111e0d857fc8824b410521ebf43089f2bd9f220b1f50d28e1cc3bdea811045768997f8ca0d850487b9383f8cb080105f885d4dc962b3a50f798299412ca0ce505a2830242c12090f049687a7cf95e87a50bf7918bde0ca0a0b0b458372c4726ed04f832c7ffc18160aab05b587dac14361e1b0bcdbf5e43bda67cf5782934f5b20a0bcb1ac98284c3c16162f0bfc87cad50221e713dc661e961802eb4167c8821c43d5e0c4105208e2cc1416ed04f9d2c217d5e49b3a5f912a7385c962e3a58f79827cd0711c3a5d408877bd434ac5a5048c8786543020c0b05058212c2e560c9b06e182f0c3c860a8345087169610020dcb05e587f2c14161e0b05858302c3c960aab0f958292c41e2b8116008954bb434b0a650672a5a9543020dcb05e587f2c14161e0b05858792c15561f2b0525aaa932d4b0c0b0b058242c14161e0b06858212c2e5616ab06a5aaa964dc6b810e552c200417e2175360528207d8742a8a504a283514168a16d30487824b43d3e7caf540885dbd194bb38140608372c17960a0b0f0582aac3e560b9b5cbc835443ce20d810574877e3514b9891188cbf305892209190f0c85c3c125a20f17cc8702962d3e9891040fb0e846232c49131f7824bb5e4b085d0f87b3ee539c20d8504968326c2d360abf05058342cf95e0c0b0be5824643c32b325048fbf494c7de172ed992c3005d682087167c88310414de0a4116387f4961002091f540882ba45f8e09eed692c5d4c2ce2f125042e85f4c10be0a9d67dcba11419360a9b0b4d8266c123e0a0b0f058342c3e160c85266d7c4961002a1256892c5c543e2a089f76b468496180292250af8877c48d0e17b10b0683105bc820bc10b6085b0de44a442328c8ac89418f61e7b056d85f6c104e1de70fe3820341ada33830fc1b6903e44b1e454db46c8963ea6467d069964897c78a165f57acba1158c82160d058fb1a15bc820c8541a0879bc167e17f153e2835b5704a1f094842b0d159e8a0a2578ec6e0961802089d5a2285895e3b21f390fc182f855f8a0bdd0b898354c2cfa0dcd0f90833c593d2fda10660a5f143ef5))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e355ac09159c1b6216e50f8499b6418f60acd23a860a3616728d797a8685ff539c2678d4d7c6b236100217150f8a85f5c16eed48d868087c043d3a179d0bfa85ce4d9fdf88d8bfe9e06b711b080104c0b1433311b17f12a3f97b3d361ab08d0b849ac2b611b17f1558696e5d6e1a1df10af8a5c343d621f090b3d825ec1bb6083b0473a8704172e4eaedb86c36ed726a87b8cb86c300413a20c41066d97efc15b60dbb3f2d857c3361b75ed27f3b75e3561bc85106ed8276c2f7608e77df0877c42be24fe7484294643061bdd0d62867f4362ffa5adede86c92346231dd0d8f1aa31d33a1b084b2eafa02c35a1b17f10b44830c31a1b17394d7c7d436155aad78da86c59c4f94234a3439a794361bb685b0d286c7e351c69c50d840087ffc1a520b290b94822a43eae0cd705db87edc109e0a4f0fa78333c2d9e1ecf05e785f3c105e080b0bfe82ce5ac1a1765188c8256c14160dcb24df7583796eaabf565fa85f953fea160f06d6bc03416ca0c850b4282e3c131e1df556bc8353c3ea616c30b0c85f2c10560d0b0f858262c2d360d6b0b488370c17861e430541a9bd43f9a0b4f7b7a8376c124e0997042b8255d0b62ebf52a6f834cc101a0d6d15c17c036937e0dcb0be585fd414160d0b0f258262c1756169b18d4a1fd33feb0d8524df8372c2f960a0b06858792c13160bab0b4d883c42fea87f58f4885a4516020a8f0f9cbafd651e2168ed5fac7c14b57dcbf58bfa858641b960bcb0be587f2c10560a0b0f058342c16161f0b0f258256c1516098b05d585a6c14960d6b18d487a442d220dc305e187d843fc20a83727a8583c1b5aad7906a7b1bd4190a0b8f537a87f34169e1fb17b7a8376c2cf60afb04a38259c132e874105528eb042d1df6f584438361c2e4e09a7044bba1134deb1775059a71bd62fe28b017fba82a3d61eabd35068a8376c2c8e1e4704ed82aec2f760bfb0f0b82c5c112e0adb0f6d831ec2ff609070b4b8281c174e09590f8cab4d4f03667e70f84793d617e20d85458082a3dfeeab0f5747ab31d4698de8f58be6858b4125a0b4f57ba8353b61eb0bf1066285f1496b60ae50644835241611ff758ba98249415ca08b32b9787f4b5eeb16c3068a8591c3c8e0d4705a382b6c3db617db041d831ec2d2e1f97069382d9d77024fdf040672dd6113a09c90af287f94142a1e1504948ab042c1e0c7b053d859ec3cf6097b0bfa82b6c3db60ddb0bed820ec180e17170efd8341c11ce080705cbae9d42f9a162d0496bf014169e0d4f06c2878642f960d0b04c582eac2d36fb650f488370c17861fe10fb0a2c043c860a8305478256416b21f190f9eb3e4414720bdd05f48ba9b74eb0bf106c287864698e0dcb05e585f2c3f960a0b0f058342c16161e4b05458262c1756169b0525bed943d228b01663ac322584098c75840087ffc1b2615f30efea3ed41a520b290b9487d5c19ae1fb70fc78293c3e9e0ccf0b6782f3c2f9ec07504948583c2fea8f34e03ae7ed42c1e17850696877d4e37d9fb58b3882ce43beaf735409a63ed62ea61fff7ada85f0c3f86082305e9822dc156e1ff7060787f3c3fbe0d7f067fa4ed4111e09290b9c85fd52e6993b58bc2834b4ffba085b052d8796c14160d0b0f858302c1316164b0bfabc213eb6b17530fffafad42fa60b370f9b877dc2fee09cf06ef879fc3dfe0a9d06ce82b4c3da61f7f60da87c3c2f0a0d2d0b9cb8903836b09290b9c85fd5d669beb5c35ab9ad56d6aceb50f1ba8ad39d6b1fff795a834dd4569b6b58fff8367de56a0b9ef35ac7ffc3deef2b50afb61ad62ce21785069685ce42fea08295f1a9d55c414ec904f95af0ad41252175704db8243d456b1739444270ad616729cb4c15ac5fc43ea61e6d04b68e8a3396b8cb50bab826dc121e8884c65af92d5896a099106ab835dd1109e4b58f3082d5d5109c4b5cf9abf8d5316a1777064faa143316b80b50f3b8313c2fead0b54e70ab5e4abb9d0b58be682ab43e5a1e9f77828267b016ba8510bdb85fd5366adce0cf9ac32dc101e0a5f0efababe31e6b0d2d2b5f7dcd62f9a6ddd0f16bd5e32e6ba33505c98216d54f20a5ac39ac200417e20d9105c8aab03366b17cd62427acd610ba0c5d47fc877f55f42090d0be6834b5eaf21f0ed19ac5f341a5a4ddd56bc8223b7a6b167b04a38265d680af940d69ac5a443d221fe10fb08300417860dc305418790c16b20a390660b5593726b5b6127f3764d617eae4e0cc9ace2a581220c9b04cd8282c3e160c0b0f2582e2d93c1e1358494907fcca2dc13585faa80a3026b0b851c037f8d62feaa028df1ae80a43bfa1eb6cf1ac30042fe21ed10568898231c6b080105f88364d4caa1e8104c883644172217910f048242412ee1df70ffb878042e020809050482ce42ffa9ce1721a8599c3cce0967056d87b6c1bb60cdb0f8387a1c164e16a70bb387d1c2c2e17bb47ea790d736aaa0350b4b87a5c132e0adb0f6d8376c1b761747050b85c5c130e1ea704ed8221c2e4eb7d4d01ae4f541bb609db0bdd8221c1b0e08c70b938269c3c2e8fd5844badf53efabad7904db6df579baa09b756bcba1142c1a16776f20aac54190ad3d558589cfdc14ca311913f982d6c2dd23ea6e9eaf1905db8993d5845d859ec2ef60afb04a385f1c144e0927042b8255dabaacdd586c2b02c48f1e5d5f042575756136ead790b61b5b542fca080d0fa9a5d5418ee1f39043bb075415b617175072834cc1ada508d77b282c8deda9c1d58fa98336c198e0b270b53a22542c1a0b23538a834cdedab0c634f2a829dbadab17f1044e87d4cc91af4d50b8b82a5c15b6083b066d8331c164e16a7043da22542c1a0b23538aaac541a661f09063187e8c14ee0bdd0b429afbd712a087728c8a8e83e9ab59af060085fc4113a1f534baa831dd41ca0d3306b682c742fda1f09107d9e06c1a2a508d0552bbd9417ba1677059182acc18c641af0b3e8321414ee6bef043ba8e857d8a08c163208ad64c039975591d8b430412223291067282d941922e3710b7066d562fe21f530bb387d9c11ce) (ReplayFast.packedGroup 6 0x167f05bfad7b31bdbf1ad5eb67d7b698fef5acdaf6fe7b43c6e1ef70fa782b7c3cfe0d7f6b467e7b6100299ed04c0b8eb333db17535eb6829743f8608230511822dc3fee165f0fef878d5ba1a0bff0405babb4111e092906d6859143beaf54d535685ff539c2534d42d88376dedea0b1f0642a01150682e4057a027abb62ffa0d85587685fd539c217cd0496858b43d7e087f72768272455820a294996b1db54b5a8611053d8376c3db60aa7044b8795d6759e4edc71ab34b5a65a09e506ed8225cf2de0b1f41a0879bc3e7208291c39822bb61db0845052282c7c3bdec5a5048ca86041816160b04858282c3c160d0b042585cac2d560d4b5996883c570220db9719671db63ea615e5050a8ab043c3a932d063d829ec12f6b1ad056d87b6c10760a6304318294dcf9a1e5705cba52c37adb080156b682a04166ea66cd6b6c5d4d6cda085d04818340c3bee085f06ef82a741b3a8e6d0f87824a43c6add0d0aff8202c1b5a16450efa85ff539c209c354228326c1536169b04cda943414161e0b068587c2d559a85b0c736c5fd41052b104db36e59b5dd1aa66ccb36c20043d02a66d8bfea4eb534da099106ab87eddad199a6df1d6a29b42e6e0bf76b46629b63ffe926d069b857ddb269926de136878dc3deed68ce136c200417e2f3ad06c882e442f221e0904bb85ddc101e1e010b80820241412c46d47468283b88db0d930405b61b42f9aa3acec36c78d42feaf06d43e6826dc1252c9acf836e1f34136e16450494bd4353f9a9ce133c6827942fcac84542d8919f56562caf906edad6043e72088706c385c9c134ee84506d885ec410ee16771df98321414eeb0b106d4bb733e75bc1356b466ceb741ca82b54b0264eb619aeddacf1d6c78d50619a3ad840082fc41b220b915a86b2903bb5b1e6105ab82f5c3e6e0ab7059cb64d3eb5b1f5304b38265d41822b50f2d6f9a041139a5ad848ab76038b5be9450bb7616b6121e16450494bd5354a1a5d4d0bfeb1d83935b0b575596a7383e35b1f3746866c6b62ea60a5d0fe18208c14460dd3045b82adc3fee0c0f0b4e8334d995a84ad053283395955ac6ad0447859154d5b17fd6a5671ab62ffad4ad042282914163e1def62d2ab4b54301caad8fa987f94142a0929048e8ab04111e0c7b053d859ec12f60adb0f6d8376c107617fd5f96732b63e0a17fd6a56824a58e81d4add286a738410fe9b2d0b168223b095b17fd0fa9b9cb413921fe5050a824a4123a2ac10447831ec14f6167b04bd82b6c3db60ddb041dafcb62e2e17970f2b8f544172ef2052846858b50c220d335072821fbce5b9ce14d968223c1052162d043fb4c451c699b2d8b22a18b3d65b092d4ea66acb6136ef7d50b22a9434cf19b32d84989e333a65bdd81324b64cb6142ad084f196c2fc43f721e5106a882c2457c2094b0f0585aad8021ad2dcb52ae0839a5b175346c68364d745a0a5d0b2e87f0c10460a23045b87fdc3c6a17f550968223dea9a17fd4e7094d354a1ad64d233eb3be56b01a12d841485ff539c20d850b16824b50c22087f0f5fa943595820ddb044bbff84f95e0b1f1c39b0e94115d862dfaa6a9434a699ba2d8400b48b5bf9a17150f8a85f5c16ee089f0f6fb5233a45b0801069482ca42e5208a90fab82edc3f1e0a4f5c4685ce43c9e1ff56810b84d5279acac11fe99585c2c1e0b4f06ed93f9c1b0a16c750e098445579a0c1953608353c1b961fcb05c78282c161636870f988292c12a2478eefe6c2ce53f9bab4d7be687f5c2eee0ddf6b467df375b9a08d70bdba5f36139ed68cf3e6c5b0c3dce17172e6c61f361b0a478f04258282c3c3623a34e866af36113a0a630b368295417ba177d687464f363fea5617228bb2b049fce0ddb044ba8705471a6110f6e6ef4341231adcd8f1a877d5259a9ecd46bc8200417e28d0d06c882e4419eee9cd04dbaa734cf1ab64cf4e6c24b56a19a9cd8bf8a9435ac9add79233ead60415fa1fb106d89e06c3e1245670b72a5a3449159ecd859b877dc153afccd0bfea73859f72414d064d82a6c2d36099b52868282c3c160d0b0f85b2b05559b1e4b066585f2c17160ddb7b7aa5b93259bf54d67a6b1334166e1df77e66c7c3c2ffa9ce10b1685efd4a1a344765608376c110e0d870b938269c112ef3a4e266e35e5719a09b746866e33610020bf16fa683644172217910f0085c0410120a090bfe8361539c2b0b106728c4649a2e0970efa6c5ff539c20d8571d2a9e439e9b974d53a682cdd4052e45516c865d363f1a8e3542a669d362ffa9ce16da687c3c136e9af8eda6c58b42f7e16f746866ad3617e2175306a282d1413ae1e7706278327c2f3e0c090b0485b4c13a61e3576a667537194a0800f6a6c5fd5cc9af94d5aa6bd5362ce2f50cdaa6c243c10520d8575c6858b5371a854da8ffb2b03f29b08010f4fa3934121e08290496a7385d71a09fd12a187a143c360b1b050587c2c2d160aeb0ff58366c2e16fb650f4882e8c71458e4deb26975356c9b17fd4e70759363f1a8e354022799362ffa9ce1512687a7cba9a092d0fe6a38d4121e781b233ead604e9d21fb10bb797f55d28a17eed126c7d4c121adb8d0b38820a42c5a0d8504cfa6e359582344706ed82aec110e0d870b938269c112e7caf43d285fbd954a166d0f8e8599c3cce0adb0f6d85a5c2cae0c270fcbabe3410c60a530699b66c541ca1631792087abb5f1b0c010fa98f545dd624a1f1e08825541a260b75069985b055a1a0825284676e3732f2090ecdc6e38d4133deb8dce708950c3c360b1b050587c2c2d16084b0b85be703471b089d2cd785c4c2d2e0bdd056d85af42cce0ab5046685c731b1bd58d044fb74343cbdd58ddcc6830fc105e1eb70507857fc17fed68cdcc6c20042be6a98d04c0b7433531b898d052eb7433131bfe8d042e82cdc3bee0a9d06ce85ce4170a0bfd4c9a7fa371d1aae8d6e8682ce5dd1b17f55b466ba3610020a816e8663a3610021e816e866da363d3a8800eb46c5fd51a19968dfe8685fc41b26988d5c46be235591a17f5414687e348cfa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd29066b87edc3f1e0ccf0f6785f3d87d9ea9d85f887ffd853a0991048482d5c2f6e15f705fb8203d87d9c29d85f885d4c3ffeb01d0f22825141a8a0b4504eb82f5c1aee0c4f044f8327c1b3e0b9f0bcf87e7c18be0a5f0604858242da609d30f1ab74343cbe080b059c85ff54e3a1f0506c2832142d0a090f0bf785dbc12520dad4e7085fd50b5adf857aa68d405ca1a5d4cd38efb07419cac51d0af287f94142a1e1504948ab044852090f063d829ec2cf617f5493082b6c3db60ddb0be6824b42c5a16fb045385c5c130e1ea704ed8221c2e4e1e9f04cfac87516c9c51dfc0e85f94182a17f5493085f351c3a090f42d6bd535908a1e9f2ea687f350b62467d06edad6042f76f6f506d885ec43be217ef4f1ab16b31c3b16710496858b43d3e099f4dc6b4cb5ebda344706ed827ec110e168706c385c9c154e09a7044bac8770f4a17ef0f5ca7535954a176f0b368798d5022ea4172d685de3d83bc41d7c0e830542fea8f910487836b539c2ae3142d6b7e13883b092947c88243bf03b9ce10be6aad34148a1645042285dbc121eeb2d0bf76c07717dac01d0b018277c13fed68ce00efffb4119efdecfff6e7fb42c9e1fcf4be667fb71fda1f770bfb8303d07d98fed8fffb9fb43efe0cff0b6fb5a33cfdbbbed65f6b0fb42f861eff6b466efb6106e0ab70b5b85ce42fea8dece5f6c5f7d87d98bed8fff879841aae08d7069b85cdc196ec3ed859cad7b307db0b3953367f7b612fe0b390fff824dc13ee) (ReplayFast.packedGroup 0 0x7ffdd53a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 73, 76, 79, 90, 99, 113, 144, 168, 193, 206] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h65, h73, h76, h79, h90, h99, h113, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b36 b38 b39 b45 b49 b56 b72 b84 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 192)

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 31 1 (by decide)))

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 98)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 48 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 31 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
