import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  (∀ z ∈ ([(31,false,true),(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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

end Packed32Bank.R1


namespace Packed32Bank.R2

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
  (∀ z ∈ ([(48,true,true),(31,false,true),(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,false,true),(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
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

end Packed32Bank.R2


namespace Packed32Bank.R3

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
  (∀ z ∈ ([(11,true,true),(48,true,true),(31,false,true),(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(48,true,true),(31,false,true),(31,true,true),(27,false,false),(3,false,false),(41,false,true),(19,false,true),(19,true,false),(47,true,true),(38,true,true),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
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

end Packed32Bank.R3

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))))) (.fork (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 26939175854093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26939175854089) (leaf 26939175837705)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 118207768879239) (leaf 118208171532423))) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 1253401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48932092846103) (.fork (leaf 48929945329673) (leaf 48932092846101)))) (.fork (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097))) (.fork (leaf 35737416605713) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412501)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 65424633258007))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 8657575993)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745221))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 51132458639373) (leaf 59929625468941))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 52232104501263))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140243660158007591654981776) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 64327403610181))) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327672045637))))) (.fork (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704738771155) (leaf 117112149942421))) (.fork (leaf 121510599237829) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (.fork (leaf 52232641372183) (leaf 65427317907479))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 118211661586583) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15772442819) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 64328208785445) (leaf 107598678076773038304034852))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661))) (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4407703) (leaf 4424089))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4424097) (leaf 4489633))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4555249))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 11543928876) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 117659287601196)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 4496334851) (leaf 4496351235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 20341569134595) (leaf 37935634358277))) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 112710479093893))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719893919480815894662) (leaf 9346855575561))) (.fork (leaf 46731190509573) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 30238650327047) (leaf 47830836371463))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 88520954929301)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 14698373275)) (.fork (leaf 33537051025429) (.fork (leaf 103914386186381) (leaf 105014032031887)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 106113677910169))) (.fork (leaf 106113677893785) (.fork (leaf 106113677861009) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 128154696997156145060937864) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 1433647))) (.fork (leaf 61026184060943) (.fork (leaf 61027123585039) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 131404458746023) (.fork (leaf 106114751783085) (leaf 64325255864341))) (.fork (leaf 34638307680279) (.fork (leaf 93696104703966975552176150) (leaf 135802505322675)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135801968320663) (leaf 66524816023607))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 4362575905) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559265))) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 48933166948361) (leaf 57730333745161))) (.fork (leaf 59929625469003) (.fork (leaf 59928551661581) (leaf 130306155323589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 64327135158341) (leaf 121510330785941)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896928613806145684) (leaf 65427317907527))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116164759) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 103972048106303450790821912) (leaf 119311441764505)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 144476007398866557538582734) (leaf 144474900589715786290544798))) (.fork (leaf 70925010329689) (.fork (leaf 106390194929471084095537232) (leaf 15772475619)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442787) (.fork (leaf 15235309731) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 68726792429613) (leaf 141303419363565))) (.fork (leaf 141303419363537) (.fork (leaf 149915694034844014924660912) (leaf 67627683438643)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 68727329169461) (leaf 151125025727869210456785076))) (.fork (leaf 66528440148023) (.fork (leaf 151729562424653919393988790) (leaf 66528440393817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440393785) (.fork (leaf 8523833459) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 68727732019293))) (.fork (leaf 139105067049149) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4276503))) (.fork (leaf 4325659) (.fork (leaf 4243755) (leaf 4309295)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4227417) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4260217) (leaf 4440461)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4456855) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4440509) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4456903) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4473299) (leaf 4506093))) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (.fork (leaf 4440571) (leaf 4522491))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335435)))) (.fork (.fork (leaf 1597579) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (.fork (leaf 1597587) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 16308863020) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 12080144436) (leaf 13087719478))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 12214755382)))) (.fork (.fork (leaf 1925307) (.fork (leaf 1990843) (leaf 1925339))) (.fork (leaf 98) (.fork (leaf 192) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xf58375a0bad01d60ed6836b605ac19ad04d6806b07ab70756035686ab41558055b0e560656812b43158115bc01583e5a0f2d03960d96c1658065a1d2d06960296e192c092d0096878b038b6062c1a2d0516808b070b7c1858085a082d00160fe6c1f980f9a1bcd05e601e6e1dcc0dcd02e686730273601cc1ecd076681b306b3782b300b34399a0ccc04cd863302334019a1f4c0f4dc0e98369a0b4d01a60ea6c1a980a9a194d04a600a6fc3c981c9a064d0d260526c0498389a0c4d02260c26e084c004d0fc683e301e361b8c0b8d01c6876303637816306634131a018c1e8d83a301a34351a0a8c028dc3918191a048d0c460446c01183e1a0f0d03860d86f82c300c343a1a0d0c050d864302434021a1e0c0e0dc0c18341a0a0d01060e06c1818081a080d00060ffaf07fa03fa86fd417e807eb0efa06fa817d433e813eb807d07bd41dea06f41af582bd00bd439ea0cf404f5fc31e811ea00f50fba07bac0ee836ea0b7501ba0ebae0d7405750cba825d005d61e740e75033a869d029d7809d071d418ea04741875821d001d43f6a0fb407b5c3768176a03b50eda06dac0b68336a09b500da0f5af83ad01ad4356a0ab402b5872d032d4096a18b408b5c01683e6a0f35039a0d9ac1668066a1d35069a029af0c9a049a804d43c681c6b031a0d1a828d40468386b830d010d4306a0834003587f503f540faa1bd40bd5f80f5077541baa05d419d58275007543daa0ed406d5c35a815aa02d50e6a066ac09a831aa08d5006a0faaf07aa03aa86d5416a806ab0eaa06aa8155432a812ab8055079541caa06541a5582950095438aa0c540455f0c2a042a801543f281f2b03ca0dca82e5407283b2b836501654332a0994019587a503a540d2a1a940a95e02941c95064a812506256089400950f8a83c501c570d8a058a80c543a281a2b028a0c8a8245402283c2bfc1c280c2a1a15050a010a870560c140415040a800507f9707f203f286f9417c807cb0ef206f28179433c813cbc03c83dca0ee503720d72c15c805ca1ce506720272e18e408e5007287d903d9607641b6505b280d907597c1ac80aca196504b200b2c3cc81cca06650d320532e02641c650632811906196086400650fd283e901e9786e902e94074a1da40da5816906694134a01a41ea5c1d480d4a1aa505520152c3948194a04a50c520452fc01483e4a0f2503920d92c1648064a1d2506920292e19240925009287890389606241a250512808907097830901094104a00241fc583f101f14378a0bc403c5c3b881b8a05c50ce204e2c03883d8a0ec503620d62f82b100b14398a0cc404c5863102314018a1f440f45c0e88368a0b4501a20ea2c1a880a8a194504a200a2f0f220722819143488148b01220e22831140888308b8211001143f0a0f84078586e102e14070a1d840d85fc0b08330a098500c20f42c1d080d0a1a8505420142e1c840c85024286210221600841f05078281c106c1782c100c143a0a0d040505864102414020a1e040e05c0c08340a0a0501020e02c1808080a080500020ffcf83fe01fe437f20bf803f9877e037e40bf219f809f9c03f03df20ef9037c0d7cc15f005f21cf9067c027cf0c7c047c803e43ef01ef303bc0dbc82de406f03af3835e015e432f209780179879e039e40cf21a780a79f809e071e418f204781879821e001e43f720fb807b9c3770177203b90edc06dcc0b70337209b900dc0f5cf075c035c86ae4157005730e5c065c812e431701173802e07ce41e7207381b3982ce00ce43a720d380539f0c9c049c804e43c701c73031c0d1c828e404703873830e010e430720838003987f603f640fb21bd80bd9e03d81dd906ec81760676609d801d90f6c83b601b670d6c056c80b6439b019b3026c0c6c8236401b03eb3fe0f5807590dac82d600d643ab306ac02ac8656412b002b38796039640cb21a580a5980960716418b204581859e085800590fcc83e601e661b980b9901cc87660366702cc0ccc8266403303d33074c034c86a6415300533e1c980c99024c86260226600981f19078c81c606c67058c018c874641a300a330c8c048c804643c301c33c0c3034320a19010c0e0cc183008320819000c0ff4e0fe807e90df482fa00fa61de80de902f4867a027a7e01e81ee9077481ba06ba60ae802e90e74833a013a70c740474803a43ed01ed303b40db482da406d03ad3c1ad00ad2196904b400b4c3cd01cd206690d340534e02681c690634811a061a6086800690fd483ea01ea7c3750175203a90ed406d4c0b50335209a900d40f54e0ea806a90d5482aa00aa61ca80ca90254862a022a7802a07ca41e5207281b2982ca00ca43a520d280529c3250125201290f140714c0c5034520a2901140e14fe0c2804290414800a07f260fc807c90de482f200f270ee406e4817243390139300e40f6483b240d903593c159005921cc906640264c3190119200c90fa407a4e07481b4905a480d2075260d4805490ca4825200527c3c901c9206490d240524c049038920c4902240c24e084800490fc483e201e261b880b8901c4876203627816206624131201881e8983a201a2435120a880289c3910191204890c440444c01103e120f0903840d84fc161006121d0906840284c3210121201090f040704e06081a0905048082070260c0804090404800207fc783fc01fc437e20bf003f1877c037c40be219f009f1c03e03de20ef103780d78c15e005e21cf106780278f863c023c401e21f700f7181dc06dc416e203701d71c1ae00ae2197104b800b8c3ce01ce206710d380538f01380e38831c408e030e30438003887ec41f600f6386ec02ec407621db00db1816c066c4136201b01eb1fe0eb006b10d5882ac00ac61cb00cb10258862c022c700580f9883cc40e60366305980198874c41a600a63c3260126201310f180718c0c6034620a3101180e18e0c3004310c18820c000c61fd00fd103e886f402f47c07a03ba20dd102e80ce8c13a003a21ed107680368e1ad00ad1016887340334604d018d10468803407d4783d401d4436a20b5003518754035440aa219500951c02a03ca20e5103280d28c14a004a21c5106280228fc30a010a200510fc807c8c0f2037220b9101c80ec8e0d9005910cc88264006461e900e91034886a402a4780a4072441922049018918224002443e220f100711c3620162203110e880688c0a203222091100880f08f83840184434220a100211870403044082208100011c3fc01fc207e10df005f0c07c03bc20de102f00cf0f04f000f087b841dc00dc30d70057080b8439c019c381380638411c200e01f6183d801d8436c20b600361fc3ac01ac205610cb004b0c02c03cc20e6103300d30e0a6002610e3083180118618600861003087e803e8781e806e84174203a01da1836801684334209a001a1c3d401d4206a10d500550c054039420ca102500c50f8228002843e420f20072186c802c8406421d200d21c0a403242092100900f10c1c400c421a2105100110f0e10061081084104000430fe007e081f043780178380f0077041b8205c019c18270007043d820ec006c1f86b002b0405821cc00cc1813006304118200c01f41c1e800e821b4105a001a0c3a801a8205410ca004a0f00a00f20839040c80348305200120871041880088386100210400821f800f8181e006e04170203801d81f06c002c086604130003030f40074081a043500150380a0072041902048018818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91d041a87f543e2a37709a14c370c3f8524298f188fc443de1282985bd8279a60531f630fa9858b411620ae70b8f82bbc14f60a9316e448f262dce3dc98f3d8311a5b9309470b824d72613e208d30ba287d14552131c98671879ca43930a250b128ba425d93174505324db266fe20c59042585c2c135532c985cc85962459309f1046983614170a0a649264c588414e938c9848687eca51930b6d0f394c326111608ca9064c278411a6174504b6829943c92162505e8878cc2f061fb304ac87f7414c5394984698320c15061e7490a4c30041be2091d066882b443da21f090596837dc7b122b89113082b9c2dce0a7b0f3d8249c68121f150fae8224c3caa17cc95c4c5bd457613389852582a2c2cb53d8985638271c14f60b7b06f38279c4f41318984618217243131e0d068a4fa266e8209e69744c7e2c18960d0b044585b2c11963ed09144c27c411a60dc904f682bc43c6621610ba54c226100209f1042d8296c2cb60d0b044582a2c121616cb04658292c15e216f106e482c241ba20c491d184f826123a3d711d384d8261bce176714a04e8263dda35c09504c7ffc3db60d3b0b7e8214a58130b7b0f834d0262c4e172715884e0262dd21f5c9404c2cf43eb9300984f88f1c411a53ff194088bfc6736209989bf8c2b842e720c509df8c247419a634910bea8341c3e2a0a7b0fae8219c1bce0899055985b0c2d26177c9b78c30041be20cd30f2a85f54112a1f811a488341c14f617fb06f38305c3f120ab30452885c26ee31e550fae49dc61bba1f829db8c33842f2233718bda822d246e30ce106284f5c63d8e0dc706bd87dec2ece088711084c5c640e2176690b8c5a4c2d8609f29738c23143f653671840082b943fe93a718b96820d41802172d12384f1c614da166d15484d1c6106a247190888e1c6112a1f809438c2bc460e316b10b40481c61af617069fd8c288c59820c229bd8c3304676127b18b5485f8412a12bb1858a820d267630b210fc048ec63eba3db186f487e025b6308d305f985fcc3c6539b18600824742dd20ae91f58c7d7411321f809b58c7e2c14960d0b054587cec2cb62ad10f0e4b2c61802281104cc85c643dd21f809858c37c419a617ed04228311419121e890f5482d9266630cad1fc848cc610020c51042887904104216809c98c7e2c2e963d509898c7ffc18361edb0b6a82b542dba0afc9d18c5a04104217909918c2c0c191d22318ff58286c1a160a8b0b658332c7da128318f0e87bb464a12031847885bc4190a0db09be8cde84119527d18ff58306c14360d0b044582a2c2d960c4b052d8332c3c3a3ed10fd28de427da309f10b7882bc414923ad186e482c2255a309f1046987bb42dda2cd18584835b43c6524d1846982fcc2fe608650632878cc5ea31f3b0b5d8342c3d161f8b0ba58372c7aa316f105788d54613e20851062887b2418920b0890a8c200c2bfa1f5c9728c80043f0136518b088238416113a518f7682c2254a30bc91928c5bb45d2122518ff58306c58a30d0b044585b2c18960a5b1828c78746f22161c9fc8c5dec40822b909bc8c27c410a2259106284ae4618f6097b053d835ec15ce0be713d0496461792164905844a64614f60ae70ba94864615da0ced1748c27c411a6096d0f368aa4616121e3306e587a2c2d752c918f36878ca69230c01048e8a044194208991048cbe842fa93f118b7a822542faa2b110f668203256230cd30bf68da824623091d0f5c8a04413320c2306f48e042522309b31888c2dcc3c652111848e87f54106a0d5517d0498461a160b9a9d08c24741a0e0d671108c288c1846281104cc824f47023097d0fae4a0463d721e989808c2f6c3e1a3fe18f5987e0a5fc31fd5041a8308c14461e7d0f1e87d7247c308ed17708fd042c3935e186b385d9c14f60d7b05538379c3dce22a09770c23b418e936e184f88234c3fd60c1b06858222c2d961f3b052d8dd843c3a161d1870c59b414da3f618584827b43c65376184f885ca43e520b0895b0cdb042c393361846985c6c3e760c751ab0c5bb43c6525618636878743e6a2ac1062d485861a161f3a9f30c266c2e160c5a9b30c222c14b52661848e8918419a52a61853d8379a64c30895041a48986123a1f530ba982d8c644124618fa985d4c2e26089305598798c3eb92fa18f8a87d726f43088b062549e86123a0cd30fa985d4c12c60b6316d0ccf04156535a186698258c14e60c4c94d0cf28419a531a1848e87d4c2ea60b6318104da862f1a084d063985db255430d7b04bd4ca86112a17d49150c888419a53ca186b385d9c14f60d7b06f387b9c61431f530ba98258c54412f21866982a9c3d4e0a7b06bd8359c15ce0be70fe187d4c2ea6096316104a48619a60d670bb3829ec1af60aa706f387b9c40412a218b8982aca644308930fae488862ea634211610c23cc15653421848e87d4c2ea61e631810c59f43eb920218fa98df045f83087305594df06123a1f530ba9858f467830b130fae48f06138a1fcd0f7982d926b83096d05844970611a60b9b0f9d87d3443830ced0f194fb0616ca1ec505594db061a16085a9360c290c3eb93ac1867082c225583170b0f0d4cb0618a21e1b0b858212a5983091d06698310c2c8626409460c2bb4161130c1851189d0418453f41842d8342c2e35374185bd8271a4e83091d066987b0c13861f5d1ea0c210c15652d418f6187d726a83091d0601877f43eb92941848e8334c14460c2305218790c4c831f5d0b6182aca5483080104f887ffc3d3e16df063f8960248830c01048e82ba42dd238009020c7dec1b4d3f8186008379c17ce0a7b06bd8341c12f609990f4c82ba42e321f8092c0c5a0416121f0b18c0c222c1395218186f88334c1a0e0b070b83829ec3cf60d7b0bfd8361c1bce098704fd8231c4a023d0105b285c943e4a1f89055982f843c860a510fec823627a030cd306058582c1565250186f88334c138a0dc50b3287e241566089104e1878e274030c01048e826643d320ae90b7483464163238018fae8a0063f020da71000c7dec2ef5) (ReplayFast.packedGroup 6 0x999140885d4c16fa244091dac292c77aa0a8b0bf982bac14c939b5848587c2c1a16088b0fb5832ec63a936b5855385c1c7fe13ab585b187fa2556b093d0ff44cad62fda0a230f9e87c541be934b585338359c15ce1fc30fa982d8c16853f35841e832d25e6b0db904bc4dcd62d02273586858242a766b1f250b1c4acd63ea6175304b187c4c15652d358fd98316c2e1609ba9c9ac379c17ce0a7b06bd82b9c3d4e22a89b1ac24743ea6175313d082d8c1bce1f5d053d82df4486b0d0714084e0d61936095b0bfa82174172a25c097eac78cc42c2085a93eac37d414453bd5846987e2c14960d0b054587cec15d62db10f198309414c931d596d88299243ab0aa717144fb563ffe0d03047b4db563ffe0d030b81834fa55ab17190f8c88ec245ab0d7b0f534f3563c1e0a930f474d3563ec61f52926ac200413e208d304858352c2d960a2b0f9585eac2e36095b046d858ec3e761fbb1c8a8316c3cb6170b0f4585f2c13561e1b061d826ec2dd6309514ca82c242e8a1e4919ca878cc2dda1625066187dcc14ca097505ec85ef43c420df90f0c4ce562f0609590b5a87ecc2cf2083d0b868298a532b0801046987bb4144a37d91c4a878cc3e8a178304ac85ad42e82083d0b408588458b1389586618b4543ee5309584f88234c3cda096d10e48ab443c660b09066187dcc6fb22d1584ba82f642e9a34c49c8ac27c411a63959120a8db9411da0a1d0f36825b443921e3305848330c3ee6164d1bec4905613e208d30636828743dda16ed0584878cc6b92178310f282a2c1a3616b50f06858343c921fb3061587a2c2f7521e5841582eec71921e489b72c200413e208d31d9282894154a16a50fe28589443920b090f09878cc143a17831d5285ad4156a1eb505da8a6947cca0a0106e8859041b621e490fb885f2c42cb170b0fa54f99610021fff0b408ae9450ca1fb30bee821741a2a0c7d04f5827f42e1616da9432c36ec1776088b0545837ac1b560d15041e82562574b0ad9060c8596410ba0dab0bee82a2c17761fb294d2c200411aa17e50ff2821742d020c19063e4ea961002091b068d82c6c11160a8b0f4585cac10560bbb05d5879243f6609590fee859e462493b2584f88234c7d8a0b0904b685d14143a16ed0f1985e0c4249312586a0823a2424b3bc50f2485f2c3f96082b061585c2c11160a8b0f45823ac14760dab068d85eec14ca09590b5a87ecc150a0c3d05314ef1616e20dd105e88299411d6170b0595826ac137609590fd987f7411d13ec5846987bb46fb20a1d0f36878cc19861f7305ec825d4698b1ff911c24931613e208d3109c8b2e472b20b2d1edc8342c121616cb0515832ac2f56171b04ad858ec3e761fbb144287e4410960a4b0b8582a2c2f9609ab0f0d830ec13760aeb1ec28bc14560a0b090f768df64143a08b10f36878cc19861f7305ec825d4470b087d04894f61613e20d991b3c82894154a1fc510e482c243c920bd10f5c8b414154e0da714ac829ec3ef6081f0477892161a0e177b16584a216121616cb05158a1e27e0b1eb30b5a4bc1612da20c90ba282dc43c912b0584f8828942d4a20c905844b41610020c0104f88247411a60cd306cc8d9e42f8a0a25055287f142c4a21c90584879243c660a1d042482f441ba216b30fb685a0413822d7905598cbe44cc23f911ec482b9c2dce3e090fc08dbc414f61e7b044a87d74182e16270b9385e9c16c639e8997cc207c3c5e08ef04c982b1419d20999068382c1c14f61e7b063d8321c182e09871f0487e6413e60bc30fac4b5e61bce0be7053d835ec1a0e0ae704bd8ffc444c21e2e9b3cc234c4fb20dd905de8330c10ba1e3306c1879b4143a0bb5055a4a1e6100209f1057087d8419c21681058487bb4144a1fc9051089f627b73080104f887e2c10a21f910f3887d8419c216a10b4082c2c3e16170b0445858ac13963fd905844b2e6100209a516d887cec11760cbb055d8342c2e16088b054587e2c3f561f0b0b55821443f220ae10fb0836642d0217c10f6c484e6100209f1042d8596c1a160a8b048585b2c14560a4b042887e443ec20ce10b4082c2417823fd98f76828943f9137d98f7687f224fb30cab0bd58e4a257b30c010bf682a9c2d4e09a706d3829ec3cf60b7b0fbd82fec140e174705638289c164e0d67057d8349c194e0967061385dec61620bed130c8370c184624290fc082554176217d506e6826343de13d598f218371411b1355985788df4410a1395994188587252b30cd3055387a9c5e420a7b06bd82b9c17ce17530fa985c4c5f813c5986bd85d9a58b323e904694d16618020df1048e8334c2fda09f506118288c528234990499823cc15e60b430f8a858f4127a2e990fc08d4642eda1f49046487b025d330c0106f8825543f9a17b1069087e243ca20d4916944d26618020df1048e8334c15660dc304398afa414e61e550b3e8d4643f022a690fc485aa476d135198600837c4112a0c4d0460824c42ca20951061487e224c330c01048e879542faa08950fc082ec41b9a1fcd04c682df43de20aa105fd82a4414f616fa93f4c37c41312214895f4c247418ba2de891f4ca3a4592232e896f4c334c126608431a144e7a618020cd30bf682acc2eda17130626827cc15820bc30f9e4cba651d22db1050e8216c1a16171b04ad89da251d308bb065d85c2c11161f1b05ad89da6631209749db4c300419a62969055985b0c2efa1fc30f9088f0416852969866985fb412660bc505f682d943f9a1fb106524a9a61be2091d066985ec43f9a0a29069482ca41bda0aa105b282acc12fa16730fe149ea6100209f10b08830442d02090b0f858342c11161f8b04e58eb0418a121a986008359c2ece0a7b06bd831ec3d8e32a10fc048aa6123a17531a9487d4a695326c10fe1492a663420c229c54c5fb43e2a0b630fa982b9c2dce0a7b0f3d8209c2c4e1727040685db417192d2984fa859426a530b631294c324c3eb9392986cc87b6252530d670bb3829ec1af62e2986f387b9c4f4126298b1682cb4177d2a298b16821da6453)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f0304694b30e10021f950bde85a042ca6090b0685824ea7e8708011e21889444e873543042e823f4668716d50f6a87e543fca16809aa1c5f9419fa1ed49ca1c217411fa0b9505f185b543fd60c1b06858222c706a0a5b0f36878727887090b0f858342c11161f8b042d8272c60a120438bf28e20a7f0737f105708880a6f071e85047749e0e13e208d304ad82d6c1a16088b042d8272c197639838f0e8587412da1e6d1fb04fa0e123a0d07042382a6411f20b19048c87d742f7209a705bd87e1a4907085b1cac4e20e11a61ff3067e87b547e071feb060d8286c1a16088b054587cec14b60b3b0f0e858742ca61e6d18884a40e1a5a0b2d0f9f4840e3cda2a3c9f01c5fb45342295911308308c3dce0d7b18014880e3f16084b068585c2c195609ab19644a00e40420cd29801c7f1c1be920038ba0834527ffb1e1d0b0e8dff63cda356093fec7fcc18ca1f9f05ff85bfc50993dfd9e3e8e5625bfb091d06f382f9c14f60d7b06b387a9c5a820c22977ec25ec6dfb200d1e8049bf6134a17a506328b6c4736a1f3b0b5d8342c3d16174b06e58adf261fb085b052d8342c1116090b0b658232c56fb080104f885bc415e217d104188fe724afb1e111b0e4e5f63f3e0bff118e4c5f618a21f61067088d725cfb0aa70f53829ec1af60ae705f38fb3244fb163d0fae4f1f6100209f1042d8596c1a160a8b048585b2c14960c51042887d8419c21e11050882c24121e0c1f0b404d6f61496248d0545899d2537b311d0fc58342c2d96171b1b5ec2c244d7b1e110f768e522557b09f11f9e82c242d960d0b0fc58586c10b61791055a85ed414393f3d8f7687844143a33890bc84ecf616d209150fa04ccf613e216cb17ce8f1d25a7b09f104698216c3d760a1d0b7687bb416120dcb0f4585aec3c662a3d8bd187eca647b0a7b0573488f62d020b09161ec34443e623c74921ec27c413961e2b15ee4c0f613e20d5b05ad85c2c1116162b04e58af7619760b0906888ba727bbb095b068582b6a6bbb1f4b0b85859aa73bb09f1068e824542caa1f410b7082c243dda1ec9050e824d414e922dd8f128299279bb1e210b3a4b37617a23e8c9a6ec27c4154a0d450584820443e6237d89faec27c411a61f35065a859243cda208d058448d76100209f10469878cc736a1f3b0b5d85a041a161e8b0fc58372c625a08509d2ec27c42c62096d062485ad41a2a17dd0b6e8794a70bb080104f887f4417a23f9d8b408be763e620b089bcec22dc183e22c90fb5833ac15d60d0b044582a2c121608cb05258c6762de2233105784fa76165a0836974ec27c411a62ad104b6879b416121e330f1287cc43f91349d9856828e2493b17910624858c2513b1e6d0fd94c27619c21790904ec2a9c1bce2740978ec2a2c149637f0938ec2cb43c5d3b1d8596823ba563b1e050b7c4cc7614221680918ecfc3462393d1d8b1885bc25a3b088b069d4d4762d46251d85a287eca723b1e5b0f4585baa623b085105088f5327c3b08110fb085a026c3b0a1110264987645aa0be69d0ec29ec18f52a1d84aa8b942643b1799061c4887653da3c1d84aa8d072583b1e7b040b4d076123a3a01068385c1c110e0a7b06bd87dec154e0de70bb38371c7a0217d51df887c543c861f5d0f6187f0a53db0c010fc08b9b46ed93eed8fc185ad25ddb17e70fbd8201a4ddb08d30508821443f160d0b0b8d8256c3e76085d0f19829542dda1f4304ba4fdb63f8617d90fac4ddb618f6097b0bbd829ec1af61f7b068382f1c174e0d6705f38369c2d323d01058c8ceb25cdb0c0106698910415d21e550f6182c643f0221a90b3d825ec3cf60d7b063382f9c2efa3d010b4987f0c3c860ab295d6cddc42fa933ad848e8334c3eba20ad05218cad411c62acc94d6c247450220999058c8e0225d5b0cd3055385a9c3d4e0a7b0f3d835ec3d0e0b8705f38f564156609c31d9a4c2b616321f5c9056c247418f6097b0bbd829ec1af61f7b06b382f9c1b4e3d011a544d4b62f0e094705dc83412525b0ae90fc04c4b610220b089096c378c3c653e2d8fff82b6c127616fd06294e8b63c2209749516c2c24645b0d0b0b65488b63ffe0d151616c7e0c1969342d85ee8fcd2485b17830fa285962505b08010fc58e3341a1609691a464df3612222cb91edc8342c49a933cd859687d3a479b0b2d05bf4f736165a1fde96e6c2cb413ee0bff06d7830dc1bee091112624fb3619a61f530ba98358c54413acd85e2879ca559b09c305594cb362f3208389166c30041be20cd10f6887c24681138cd8fc58212c1a16170b0655826ac4e99374d85708db224e9b0b99062c4ed3619762db095a6c26644542234d941487c1a7a9b080104f88314410a21f610670878444b01214d846985bb42f6a1e33045a82ad4118a0ddd10c487922789b0a7b05534b1363c221f909a26c787455a2161c9c26c7b2411e1284d84328bd445b61204d8400827c410b6165b068582a2c121616cb052585a0416120b610628496362c3a08f114c6cc32414b5318d953082b9a431b08c51f46c33843c912e8d8628821443ec227a89d46c5a0416121fd1045887dc2791b0d0b0f9d8b6c2691b090b0b404923614962e8905458596c2c39208d8f12878ca7e1b1f8b05258342c15161f3b0b2d8b6c472b1230d86f8820a43c520b649a86c247419a60b6304b189902621b0df11306831342e92094905b2498361be20b49066482d92641b1fa304bc4883619a61f530ba98c68412c608f30f5382acc401b0d7b05f34ffd62e720b3906674dfd62d223cf51dfac97d457eb0ae704f3829ec16f60c7b05538e9d24beb091d066985d4c634208f30b3e82a9c2d4e0a7b0f3d8341c12ce3a0106e14f3d65eea0aa7053d8781c1a0e0ae704cc87d4c3ec63ab497bac24742fda31a10f738279c1af60b7b0fe385d9c3e0e09c704cc8a0446922097d0fae824f44fa936758685829aa4ceb165b0f0e4e9d63e0e3ff0953ac7d041096170b06c54f1d613e216cb05158df641611387585a1824f4133130758f3d82c1a40eb091d068382b9c696a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd03199d8288c1bea1e9505e387f1c2d1e0a7b06bd87cb443a9333b848e8359c16ce0a7b0f3d82a9c2f4e1f5d0b7482d8c3e793e3b848e8234c19a6098305218790c3eba0aa70f53880ac14f60d7b0fa782b9c17ce1e0b0559825cc45b6085b062d8342c2e1616cb04b587cec137635510f1987a94174a1e6d068187ecc11460d530b7187c4c65b70c050b0748b6e50e6161c9e6dc2bd441b634db848587c2c1a16088b04e58e4c241b708011cad8232c1996088b05458312c14360851062885b543daa255b86108fa6a72b716f1057888cc41896088b060d8996a6cb72a5b132dc5b544b361ed4952dc7fac18360d0b044585b2c14b6251a922dc2a9c3d4e0a7b06bd8359c17ce3d0104114de6e128e1f0493cdc217412b60b5b06858222c139608f5168d4d66e19620b0892cdc20042de20af105a08866e2c4216809f4dc25042d012e9b847a8a26c7c363a9b8ff58306c14360d0b044582a2c2d960a5b06658946a5137090b0f858826e1a16088b04e58b46a6e370c1b13e88222c14b6161c998dc332c15160a1b11f54b46e2e96085b128dcd7ac3c39391b86f882aa42d521f88908dc374416113e1b8400823d46685361b855885a024c370c8706c38cb325437178704a382ee416093c1b86a2825b42dc21e48920dc216c6816281b86858256a6037093b0b9d8342c3d16090b0b6582b2c57d716f11c2e82bc247d717751b254f7ae2d8a0d310f7c4d7ae7da2161c92f5c24ec51160d3a94f5c234c18da1e1d042d8296c1a16088b0f9d834ec2ca61e530f7182a8c3c6534eb84a8879443d3237b104cc4c3ae11da08550fa64fdae154e0da7053d87dec49093b6b860d8f30c6dc2088b0b428296c3c3a161d0f368234c3fd6081b050d8342c2e160a8b0f9d830ec16761e330b318e0aa58d7080104f885c043e020c610b308c6ac2c3a085b052d8342c1116095b060d834ec6a86085d047e85b542f7a1e850b294c6ae11a624ab047e833f4415536ab863d825ec2ef60a7b06bd87dec1ace0be706d38a502495708d3141588cac6a8620ab842e8256c16b60d0b04458216c197637fd0f0e48cae11a61feb040d8306c14360d0b0b858222c1516095b0f9d8786c14b60b3b042e878742fca1e6d065a878cc13ba382b85b98214a5057364b0f428f30a4057080104f88234c6ac60a4d17a585c043e020c61053085e443f16084b06258292c1a16170b044582a2c12b61f3b061d8306c1a76165b1aa1878742c3a085d0636879b411fa1e3305b98de2a5e9708011545822041902234b16a5858724697264b0f0e8b52e10b60a5b06858222c12b60c1b1aa18217411fa364b84ca85b524c9708d30f368f62c2fca0b351a25823f45d15344b93c585b54132a085d04ad8342c3f162f8b843a85e426f173c0b0b2949e2e18363cc3044587e9418960c509ec5c234c63161ed50ff58342c3e76356098c5c234c11fa0cfd1745c217416b6088b065d8d5825517080113c18ec2c3eca08e5056a87fac1836288b86858222c14b63f0b8f0e858746e17096d0f368c2ca76172ff31a05878742c3a0c6d04b6879b461660d0b0ff5820ec12763543042e823f43daa16d50ff285ef459863c0b842985a142cc5340b84008216c14b60d0b04458242c1836274297f9c200413e208d30fff826a41b520ba90fd48345c3c6e0d0f0f878363c109e164f06a7878041a02089d0f4e8aacc50e6161d042d8316c14b6165b068585c2c11160a8b0b6585c6c2fb61e1b05ed8306c1a760a4b0f6a85b546fe23c7d0fd282ce42ca61e531a398f1cc2f220db50f0882c2412da3fe1055a4f1ce3c6a1e910f3a4d1ce11a61fff1c39c35cc1585287384f88a6cc3c3a085b052d8596c1a16088b054585b2c18360a4b0b6a87bb410ea309d05844a6ce12da1e6d18598342c3f161feb1b9982cd43da92ab38fbe87ae443a60c6d04b6879b4766630b306858920a616709f1046985b2c3e763f609b99c27c454a217909d99c27c411a6161d042d8316c14b6165b068585c2c11160a8b0b65828ac12d6171b0f9d830ec1a760a4b0584878cc3c4a08d31e3e878446fb21fa5059c85e442e621ff7049a879d41ae60c0505298583c2cc60919049287ee46a5a0a7b121a4874e11a61fff0f0e8216c18b60a5b0b2d8342c2e16088b05458352c2d96096b0b8d8326c2fb61f3b0fdd8792c2f96166b0f0d8266c17b609bb04658306c1a760a4b1b388dfc417ee3c93056a8f1f43d4a0ba50fd282ce465263a93067087a444f261f0d055187e4c3c661f830fb9826d44ac12793846987ffc53261e330fc187cd4136a1f730fc9825e47a392993846987ffc15a60ac30f3a834d46a3a3d1c9d49c5e441b6a08b49949c27c476e23a509e49c27c41be208d3066982f943eaa31e30fb68b78c174a1fa5059c87fdc57c6179105e482c2410921e490b7685ed413a21e33055a85acc3d660a5304bc85b8c181e0ac506748df8c14f617fb06f38305c3f123d01055985c94138609f29bf1c211c7d060ae30f7c4af8e13e20ce105848372415e12de384f88314410a20ce105e482c2263c73ee310f1c7e9478f93ee39e3e87a94174a0b3904f885bc415e228e30602836c43d9217910f1a829d251c709f1046987ffc3f2609790b1882fc41b620de30f1982b0c3f661635063a4d58e100209f1046987ffc71463d230540828dc3d3a168f14e18b08c10b60c5b052d8596c1a16170b044582a2c2d960c9b05cd85f6c3e7609bb04658292c11da1e850b7882bc46aa20cb105d282ce41612096d0be885fd43d2a0ad50b6a87d3413c61f930f1982b0c3f66163511f04e28e10020b010b8087c043cae2c231b118d50c10ba3943047e88c8e17ca1ed49e91c20044f860c810fdb8b08c6a863623042e823f4172a16d49b11c234c12b60b5b06858222c10b60cbb1fe14b08e11a61feb060d8e08e1a16088b0f9d8296c7f871e1d0b0e879b4438127c393c18870c578708010fb2823942cbe0ad5060d8222c14b629c38f0e886442c3921c39fa187e944086085d047e8f30c2daa1ed50ff28b30a7987) (ReplayFast.packedGroup 6 0x177b06118fabc195a220d0fa98343c3ec62beb0fd74fabe180234af041a87f54112a1f8105788255419620bbe9657c82bc515d34af8b9682efc715f0cb105784a2be16ea27fc9857cd1c4180120af86568acbc18462e2f18d08c8f418f52b2f8bb3883dc1af61ee70ba988aa444c216e3057785c7c13623e2f8576833325c5f0c2318d082b9c13ce0a7b05bd8331c785f09c71a174b0be7f9e0cd29a17ccb3c1239242f84f88334c1612084912678ff3e1b1e08b30bbf832b4699e0c2314e782a9c14f60ae70fa987d8c57d61e6e94e7c247463420ae704f3829ec16f60c7b06638271c659f1fd510888e9c4599f1e7d05aa4d33e4e9e091c9267c247419a6308f1447832b4531e17331f2789d3e1ace1767053d835ec154e08e70f6387b9c44c222a90ba982e4c1afa1fd49f27c308c144609831c2782a9c14f60ac7041a8379419ea0ce1174885ad2709f31a1057385b9c13ce0a7b0f3d82dec18f616670f838271c6b1e3ff11f048ddda6b1f091d058a8310c626d298f848e883dc18460a23110682b9c13ce0a7b05bd82a9c3cce0de704e389d041b861e7d0fea4a23e3e9e30f69847c334c196621f70fa78d83c1ace1767053d835ec18f60aa70b8387a641332310f15f5823ba621f0c01048e87ba413d23eb09b07c308c1446174304e185b0c13060daf14078379c14f62df71d084a03e1002091d16fb87d74528208dd0f178ba4416ea09e10b5a8800c12b12df78553829ec1a0e1e99040c8244417b121f7848e832b441ee0c23051185b0c441a0ae704f3829ec16f60aa704e387d743c7a0834987bc2dd472f920f794908a4a46bc2245a9bbbce2a41685277786568e4d276ef0dd118384adde3d661e5299bbc32b44f41237784e1830e27aef16ed0fb94b5de13e2085b0f2d8342c3d1616cb0b758bb2416112e7784f88234c2f921e2517ea8307264ef1e25199b489de11a616530f2987a8c1546085d04ad82d6c1a16088b042d832ec62220c1c9ddbc37842e221f8099dbc2f944ac123b7867a8dfc27b6f0c6d047a878726b6f0c8706c38c872736f0c7b0bbd829ec3ef60d6706d38d504144526b784f88234c2d5a1ead0bdf859fc183a085d140d8216a716f09f1058587c2c2e16088b0fd58272c16121611051282f62666f08d30f9d87eec3ee61e329a9bc2c9415652537864d82e6c2fea0ccc989bc7d743cfa0dd49f1bcc1d4188d2e3784e885bc26c6f17e9057187cf2746f095b104d82d6a646f09110428488de3ece1f7b0afd4b0de513634379b2d87d2c11960ccb056585c2c11160a8b0f45830ec14b60a1b0b9d878743daa1e5304d985f742cc539d790cb8a65c63af0df1066985fec2f0e0de71c8d82acc1332170706bd8231c16ca0b25045285ee43f120d31047c4835e3f160a4b068582a2c2d96165b1b588587266af0c0106f88334c158a0ce91e2b879ec150e0987066c87d643cc216450fcc87b0c16321fc318b882a6278af091d058382d9c1532097d0fe14a15e3f423a96982bc5bc42e960ccb05658342c15161e8b04ad8286c2e76085d047e85b542f7a16529ccbc2a9c532f0a7b068382662432f0c470f3d82c1c133136978fd082bd4752f371b168b4aa5e128616f5051148a5e11a608830541832d2692f1fff0f7e8fc5a712f09f1047687bb4423620309f8bc28f410b92f1784698348c3fe927178f968a562762f08010b788c39c3c8217909e8bc23b42c392d178fff85d547e0e2e27056a85af442ce27671bf387e2c18960a4b1ade8342c11160a8b0f4287cec3db6165b057e878742c3a0b1d0b8e8ab426fcf080104f88a79c3f4a085106288790416c20b090f6482f244b1929e790f38b39c2f2121e78400827c43c820b610b7882c241196088b052d87bb42c392ce798738232c11160a5b043a8587261cf09f10b7882bc41ba21ec9058449d9e100216cb068587e2c2e96085b0b0e8c59c3f4a16f10f208be2a62cf087504284859e3ffe3fa70fc58312c149635bd06858222c15161e850f6d8596c15fa1e1d0b0e82c742e3a370a9fd3c27c46b4e174b04658342c111616cb052d8f69e3c3a2da79d04858726b4f08011553822746d4e1fa51e2182144184216809b53c20045136219b05784aa9e10022f27144d82bc42c4216810fc78253c72b20a5b044587b6c7d8d2f27840087ffc3f4a1e851e218214418a20afd06108338415b6168116a38342c3f1e094f1f854b89e100216dd0faa8fa1c17ca1fe515638216c18b60a5b068585c2c1116090b0b658792c11961edb1f6385a046b8e1fa504288314419c22d469ae3c200413e216f105788afac1042249c9f63c7ffc3f1e094f0f4e880ac15f92ac78400827c43c3a161d059a825b418a217910fd282f2451360b090b658342c2e960af1041085a043f1e094f1cac4b51e100209f10fff8216c14b60d0b044585b2c11961edb0584820443d921681057887a743d0a0afc9a23c7874610e161c9c23c3004123a0c7b049382a9c3f02082d0fe687d741a321e8d0f9e82a6460ea17a69ac3c341c3d0e3f6d054c4a61e11a61e2304918294a7d0f1f8b06258292c6b7a0d0b044582a2c3d0a165b1898878742c3a0c9d054e8dc2a610f166d05368c2ca7e0f16d50f6a85a541bca29fb19834ac1e149216309983c200417ca1fe515038b7ec3f4a289b1b2d85a0411960c21044585e4414b60b350f0e4a81e10021f8b04258312c149635bd068585c2c11160a8b05428242c3c9608cb0b2d85a043c3a162104b6858c411e12dfb84008f10c10a2255b06284a7ee10021fff04d482ea43f520d170f1b8343c3e1e0d8f0fc78213c2c9e094f06a7878044376367b0fd282a1413e20be5116d8216c18b6165b068585c2c151616cb0f258292c10a20c51067082c242c62384c9b3dcd6f42de20af11bf882fdc157226bb055c880ac45b61f4f042d857f41a1616cb04b58d5443d4a0b390ffb87b0c163229bb0bbe8219c4b770a7b06838e802537716e306498cb6a437708cb04458296c45b536bb8b368a3024d7716f105788f8ec186a17ed101587d3c3c16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36fd1b5556e8618021fd5191485c84500153a18f7d827ec14f60d7b063d8b1badb431f450bc187ecaeb4308d304ad87ceca24145a1840087c2c16b6168106b482172e34308010ba5834ac3d5616f104ac835043dba08e8bb50d780495420a7b0f7d8359cd2022eed1fd852a862ff60de73480888dc7f6142a186858222c2d9608cb15f5532861a726d20ba50ce46c16c954a1846993484603608fd0b298794cae421ee30b51878cc3e760cbb06858222c2e961f0b15f555c8611a616cb04e58372c1a16088b0f45824ec16b616bb0b298794c2d467120b690c7f14ac414d21aee08c06c8242085d04d18794af2430a7b2c90c341c3d3169218f058340c1aa5712184d1944863c661ee3042e5048619fa08fd042e578863fde2cb10fb7538862d821fe8bb10c98347599562185328e6d419d630c9101f56886123a0bfd361052886154e0de71e808247410460a23053e9b08614061f5ca610c2a9c3d4e0da7053d835ec3ef61efb0ffd85decd2017021b9e08334aa0430d63067c5808614da2d35060e5ff0619321f04afe0cc8b410b56fc184f89ef0411a577c184f885b2c14561fc905845ef0619da0aed15485af062fba2e70a5e0c251414c973c185058202c156563c18b2585d2c7a397dc18b718354abb83095b05ad85d6c1a16088b0f4585d2c1396168b15f55a7062e8a49c18b3687922e38309f10b788afac56fa2b06bf60c78943f915ec1846987acc10c54ec186858222c2d961f3b052d93e02f58308cb04458296c12da1e1cb960df30413e152c19b5382b52c5833db71f3099902f98316cb05cd9830416114cc1855882812e9831e95047687d32c98370010b78513061002090b05cd85a042d6217950566543066cea090ab060c32c47c5d40c1840087e2c2e960c510f2085bc2ee83166d0be883232ce8308010fc585d2c10a20821057852d063ea650010ba954d0612161f0b06858222c10b60cbb0f0e96e042c3955418f9d8296cf2814541865d9e5063c3a161d04f88234c19da0aed1668585065322379aa0a0c79ec2dcd7e418fa987e342dce1e7b0b135d906d5020ce119605990617ca4480a320c85943c357a41840085d2c2c3616f10f20832d2a48309f1048587c2c1a16088b0fc58272c18a2365104285910613e20c51042882d848e016841842d8296c1a16088b04858306cff033e1b2fc0c7b542fca085ca7c0c27c411a62db11cc159e0616b6278304458ed32b70309f118708234a97032db11a265ce06142a1ed4a9c0c2174142a1680a1c0c27c412161f0b06858222c10b609cb1ed35960610421674a2c0c27c410b60c5b068585c2c2d96171b0f0d859d4156a0d111ae05ba0613e208d30b5687ab41039668198738e25c72917a818fc58f23441ad6a818670825b41569728184de8584aa503177b10209780285030c110b405f20647d6085cae40c5d2c3fd6265aa640c216ca1020a5aaa40c2994723a1e1ca240c31b43e197881b100883dc1846294118c688832a1030d0b04458242c11967d00af80c27c411da1f75040e8e5242cda47018f0882c22f60330fd250056c0613e2090b0f858342c1116174b04e59d402fa0308010b7882bc410623070ba80c5bc415e20cb10be882c22f2031f89045282acad2030c0106f88e46c4f6209510f288eedc3f115e01863d825ec14f60d7b06b382f9c7f61460194088c43c13315a0186008ab5412394a0186369c80616ea08ed040e5880649fe0cd2a100c7dd449a17c0185118359c2ece35e1053d835ec48b60de70f738b1fab0030c510bb08238446b970019aee835e2a0032eff048e58006123a0c7b0bbd8e6dc14f61f7b06b382b9c1b4e0c230fa989bfc2ea535ff848e87d4c2ea6327f0f63835ec2ece2eff86118288c4dff167d113e4ebfe1802281104cc87ba419421f80967fc334c46fe24ff855387a9c14f60d7b06b382b9c17ce377f86118288c3ea6175304398b08246ff091d143f829ec1bce367f0f738279c1af60b7b0bb38271c5fc1367f8fa985d4c5006246f193fc2474106a3bbf0fea4b1fe123a0cd30fa98cefc2ea5287f848e82b1c15ce08350fea87d4c2ea63bbf869e835f43eb933bf8bb18358c5b413dbf8fff830345c7e09ff0f6b8275c3eee08f70b2787a7c133e16df053f87dfc3bfe2db11cda832b43e7616bb068587a2c2e960dcb126f8ccc43ffe2beb05b787d8c3ea60ae704f3829ec16f60aa704e38c2ba527f28df053d82a9c7b1230ae971fc88fc18ae0db70b0f8357c443e1fde911fc9f7c130a0b97055b87c7c443e1f9e941fc2af43d7a0c04901fc20042de20af10fe88d86a4fbf2ddf056b82ddc2d3e087f110f85bfa5bbf080104f889b7c16a21751067b8b6c43e760d0b0ba5833c24dbf329f1daf820dc3e9e0bff1e6fce6d449bd2cdf86bd87fec723524df840085a84553d28df86008341c158e1e99041a87f54194238709dafc334c195a265f0fab879dc1666269f06118288c52bf215f053d8817a42bf0c7b05538c6847d1230ae932fc334c733e17970b5b85ccc4d3e0c2305118817c14f60c7b05538b8ba40bf0c01048e8341c158e0a6704cc87a6457121fd5049e825f41942244105a14e67e180220f706118883456de1e8104c08f07a4d3f0d671d0e8a9ba553f0da10b404ca7e18020df11b0f833443da2098906c487c241bee209f86568334c2fda20f706118288c441a0ae70b73829ec3cf60aa706f38589c2e4e3fb11a8687e3414e6176c9b0fcdfbc2fae179f04bf82ffc443f0cad1e0fcccc441ee0c23110682b9c13ce0a7b05bd8331c154e3c2e9bf7c37c45b6239b50f9d822ec197616bb068585c2c11161e8b0fc585d2c3d561eeb0b0d87eac2f360a9b06e585fd442de0b890bc4830dc195a20f706118883415ce0a7b05538379c528223b70b8b4adbe123a0ae704f3829ec16f60cc705538271c3faa32291667485be100209f114378318414c20b909d37cb7f415652a6f86b385d9c14f60d7b1637c2a9c3d8e30ae9237c7b1c78b20a229437c90bc585e2caf05538369c14f61f7b05638359c15ce) (ReplayFast.packedGroup 6 0x171b05cd858ec18ea72810fa65f1261086176cae24c30041a0e0b070f83829ec3cf60b7b063d8311c13ce1f8106a982cc456396049848e8334c3ea6618906a982a643e260c93058382acc3eba1e7b0f628210c2f4e08170f9e8363463917d8984008a26c54b60af10b7898c242d6216cb0b408342c1682085b056a835342c396189848e87d8c13d25e8992948354add1308ed0f4a8587410b60a5b06858222c19360b9b060d8c4c42fea74c1055e85b52f9130c8f062f8295c123e0b3f0f1f828fc176e08a93bd8830b43e5a0c3f047682dd4cf0266093e849bc26134a17a50432831945b6239b50f9d85aec1a161e8b0ba58372cc6130af1219885bc2fa134d310b0e9bec410b61eef06858326c173617f5388495bc414f67008b884c24743e321f5d273882b9c13ce0a7b05bd831ec3e0e7e30b304c2474ade20a7b063d90fc49a62161d21c08216c1a160c9b05cd85fd4b7e21eef3804968043e3209990fae87c1c50524e70b804c247419a61e990f8382dec13ce4e710fae8324cd2421f6304b18d4dc54355bf18400832143d6208cd067887f04ede143f1840082fcc134a17a50432831945b6239b50f9d822ec1a16170b0ba58216c2c5672011748832c46fb20cf106889dbc614821680ab78c341c1ace0ae70f4c8206481e20bf304d28b6c43e7608bb065d8342c2e16088b042d858ac2f360a9b390085fd45d227a7106588df6416221f2ea078c247411a64d310b0e8216c18b60d0b0b85821ac12d60c9b05cd87cec137617f53d3887cbc9ce21f5d045e825f43e32085d0fe187bbc13060c850f5887f142c0a080506788304c137208791081878ca9ce308dd05b1821741aa616e318755e9c6123a0919058c87bbc3eba1eb105b19f70419997c71a4388937ab8e309190492830e298e3094526505d1c63f160a4b068582a2c2d961f3b0b2d9e50290e3090b0f85941c61a16088b042d8272c19764b80b7d8c32143d620af0bbd8cfe44872227a106ba8279c16f61f0715fa826643d32460127e8946c41b9e5a0106378ffd43e5e7a810f7782514150a32370fe28f37ae3630d310564546c613321e99230093f44b4023ff506968323c18be0dcf0f97831bc3dde1fc504428251479be5e30b158c24741a0e0ae704cc87d4c2ea60b3d1910552c654c20d06b258c2e843d421680bc58c78cc2dda0a1cb458c2d043c9148b185f18c3aae1631f2d21c88fe44b7a140b184f887e2c14964231068582a2c2d96165b058485f2414395b318bb08cc72d6631fff0f7e8347413f95331851692802c6630a5b25c050cc6100209f11c578eddc16114d318ba58232caa630d0b044585b2caa8179318f9682db44cc21e73160e85b9aa2637a81191b584c62ece1fc2a098ca56444c17e31ad0082662bc6339b52118958c49fa21f2eab18c200418a208510bb090a02b4631eb30f195a8c63e260b04a518c24743ea617530bb18c88284631f8b05258342c15161f3b05758c752a8631f3d064a8cad288632151048e5e0c619a60ae70b73829ec3cf60de704c38f56415657fd1846e82172bfa317c5056282d929fa30c01048e87a6413320b19068c88ec2b7a371d13f685af463ea6175305be8a022a7a3080104f88318414c20909046b8295c1a5a17910fc58292c1a160a8b0f9d8596cc3a171d18f7a93084ed4161d196d8907467ffa08d2bf68de344bda30c0117908a4a46c6a1fc305739df8414f60de715a6837a46fea1f80a968c27c411a616b30f1985bb4143a086d04b6879cc16121e45116e5e3461802091d066997544e7220a7b05538d8d42dce09e70f3d82dec120e16270b3387c1c13324601049e82d0c3fd20963053982b042d820c4caea8c334c2fda2bf50f2185d4c6c6a0aa70f53829ec1af60d070ba382f1c3ff60be704cc82acc16b20cf305b28e46c1be96651860082474e7220a7b05538f6246c6a16e704f3879ec16f616270b3387c1c13323491049e87e0416860ac1044a8d68290a30c0117908f624525236350fe185b9c13ce77e10f3d82dec3e2a0b630bd387c1c3e7a34911ed85ce4615ce689104b187d4a872365613cc85f646140e174718585b64612aa1f80a6c8c37c419a60c450522832ccd3c17991866990244155a0b57053b87c7c10fe097f0599822cc19525a913af08288c1846295f0fd0858fab52340e10fe7833d4476e1f8b05258342c151616cb0f9d8596c9f0275e105118308c52be58918696858fad123091d06838299c70e9509192688ea5ac1230911126a50246fa2278813100883dc14460c23110682b9c2dce09e7053d879ec16f60de7048387c1c8c026160be88c20041be20cd304c283114148a0d97065b8343c2c3e089f0b4f85e7c196669e106549338415ea40e10b67825142e7275e105118308c1306174325f082e843d421681048587c2c1a16088b0f5582aace0220d070f83829ec16f60aa704f38c682e0231e9904cc820643cd20959052c82384716e0b98bbf0c247463421f5d04f3825f4b7c30b7b35f0c7c1c3d314be191db87e2c14960d0b054585b2c3e76165b069693e02ebc30d670bb3829ec1af60aa7047391d82d3c30c01048e8347ca1c22e2f061182a9c2d4e0a7b0f3d82b1c15ce0d470673820d43faa1753044a879f43f020955065082284a2c15ce18635879ac5e694ce1bc7087ebc3ec6460111a687d4af1c30aa73100829ec3f5e0ae71a6a5438641ee2a6f068f5038657ea1f530ba990d84154e0a7b06b38efd418454761848e85c1c3dce1e990ba98898445520b7d05c950d86a00231711ff857586d0825c810f0e858741a16370ab2b0c31ec2ef60a7b0fbd8359c15ce0da71254545861a0a0b92b0b0c2474569a2311155a579861a5a46612730ce56487025661842d90a8414b5466184d285e945b6239b50f9d85aec1a161e8b0ba58372c57d55c6186f88334c175a1fad0f3787d8cfc814461855c9e202f0c30c2314d08797c41ed48618fb187d4c479216f8b030c33d45d1940618f0e858743cda2288b7d0c27c42de20af10be88eb42cf43165b27c051e8612f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff7048c82494f24235b6ae7cc27c411a61e530b2987b54c1f216a305e89fde43c6630b30584858d4d6f160f98b3187d14f5b17f7984f88234c128a16a305e8879643c6630b30584878d4d6f30d730f64879d2e6f308013abc87d9411ca1fdf056a87fcc3d0a3a9ababcc234cc0f20883064182a0c2dfe082f0ff987a14a2f3289b0400929e4fcf30d0b0ba58b46c15e21ecb0b8587c6cd4f216811b5399602d4f31fe53d20529e610020d4b0b6585c6ca8f216810ff287b84cd024641114b551e613e20d950b3a831d417920b0904f0825b48b021e1cb03cc2004cf0273d90f179dae43f4a08650b5283694150a43812ddcce564d773085b062d8296cd0820d0b0b858222c3e7609ab061d826ec93720d1d05c187b746262433904ac526e610ba0a63055e832f4bd721e6d36d057ae611a61e330b768ccdaed7308012e9c826942f4a0c6516d891984736a1f3b045d832ec15760d0b0b858222c1516174b069587aac3fd65c810fd585aac15e26b39042e826543d7a0cbd056a87f94c782168104748278410420c5905ec82e62d6730801068e82e0c626271a1219cc36543dc21680ae9cc27c411a6289b234c8e56410b60c5b052d9a1041a16170b04458352c2d96171b0b1d87cec3f761e4b0f0d830ec137608cb060d85bc415e22beb201c834742fca0b8318988da9c1b2a1ee106e88e25ccbb216b50584826d43cda09c90458878cc12261f72a01cc200411a6085d053182654197a0ad50ff285a04e382082136d08d58412e973d98ff987a1482422043174d89e6abbb33e1b042e5b766137a0995066a828d42ce965d98bf282e0c196979d98ba58232c1a16088b0f9d8296c83a161d98f3685e0c2d461fb2af6cc20042d023a5d05e0833c2adb30b830bc19d684e3317ad984f88234c3ca616530b3182b4c2f061e5904f082c242c620cf10658822c41a2564d986b987b2412e978d98400831dc131e095f3740828fc10b617a104d08dcd2beb3495934ac9ed648eb25b590fd0828fa8eb31fa1052b5ed663f420bb6adacd2d643f420c5ea5acc20043f420da10b508323c167e1e3f0b409356612161f0b06858222c10b609cb065d93e02d2b31fa1048f5256613e2665906848265c116e090f0fcf82b3c4ffa1e852b2cc5ce46f396659b9cc9ee64a4b227fd2e2c961643d0a4998a92cc25dc19ee09f726cc82edab8b327fd1ade96164d7323a97062882b841b9d78599e268341ab0b31f5f04ef8317c40561fdea82cc24ec1a76173b06858222c3d1616cb052d82b2c8b323ed132cc5ee6612be7e98adccc33dcfad16b999d4b85ce41b9d7399846b98e62a7330a851bc158e6613e2090906eb820dc14ae4d998ff9880aaeb330bc51464556663d8a31c8b2ccde6642c3945998f0e9e666dd021ff304fb89ff293337a990f9f5c6662ca60a5314c382b742cc57e99863b8263c2f7e167f05bf9ba0448360a3ea34cd34c4fb117a9984fb96a664ffa3a96b54cc2004175217a904ec87fdac5333543042e50a66165a1e851bce85ce416720acf069782494ea3278998f4c830041be2091d06698341c2e0e0a7b06bd85bec1b0e094705538231c2ece1f5d0f6187f0cb8e21e390f218356415660b650f49830a43e0a0d2106485d46619a616e905219aaa411c60a99055985c1c13860d7b3098584662f260c7120f49d864c2525fc92a145d86613e208d32ef497f24c852582938b482374d5521ead04d68355c18ee098f04af85efc2cfe6e812f5485f3c10b60a5b0b2d828fc2e720d0b044582a2c12160b9b04ad8306c1496085d2b18821449c920caf0ff0822fc124a261b138b87cb414f662b0aef4c27c411a6393513bb830b43e5a71690f56826b41b5a167f05e9828fccc9208bea0f4d84a4123a5fc92c14831748dd25ea93858963a28dd316e9052182a641a0e17070f83829ec1af60b7b0bfd8799c2ece09e71c8d87f0c1aa621810f898370ab1d30cd32c90829ec3bf60aa70f3387a642e0e1f0706bd82dec2ece09e706a9981243e260ab315f4824944c36352d0f888224410e17d698400827c416a2175104bb823c4cad3174b04658342c11161f3b052d98742e2d3080104f89cea416a217510fa8825dc19ee08f10ba587d2c11960d0b0b858222c3e76166b052d8b6c42c3a1e1d323497f24b0526aa92f5496ea2c8d308d306f382f9c726a0a7b06bd87cb41a0e0ae70f5387edc15320ced0f34986243c660d370bd9826cc2ef15ba9afe4960a4186a4128b9d4c2004c2525fc92c1482374d5525ea92c90829ec154e7c8920d487d9411ca1f970faf8277c15aa24d11b8d506a6ee5253d1335457aa6195a3331167f85bd4cca24850b354d648414f60aa734549f222d55316e9052182a64160e17070f3d835ec2f4e1fc70bb3950c2e9530bf30bf9826942f4a0865211896002d15308010fff8ea5c10ca0c6512688d36c173a0c9d21948f36aee5308010fff87e741bae0a9d059f8ea5c10ca0c651e6d8d36c86530afd056d85b6c3db609db068585c2c11160a8b0b658792c18960ccb3894cec5c6b8e1680b094de4841bcd4129866985fb43d3217070f83835ec16f61fc70bb38279c1aa61f1305598210c4fa952299bf89d1c4187d42298fc58292c1a160a8b0b6587ceccf415429bde4990a6185a1f532df08279ab053091d0f4c8341c3e0e0a7b05bd82a9c13ce5e88afe4c334c3ec60963055987c4c164a7921150d5ef26100209f104698334c1b0a178504cb822dc121e0c1f29648228c3ec609630bd782acc3e260b25150d829ec1a0e0ae7054c85d4c3cd21f2d058f82a14c98243490fe8829ac2cd60d0b0b858242c3e962870a964c37c4123a0cd30f4c8341c160e17070f83829ec3cf60d7b05bd85fec154e1e67040b8231c2ece09e730248354c19261f130fae82acc10862be904928d4b4ec421f891186858a41b8a261aa1a4c228c3ec609790bd75b52618020cd304cc8341c160e1f07053d879ec16f60c7b0bd38279c3f020d53054a87c4c7a821f3ca724c2e542daa0abd0fa6599262eea1e9537408216c1a16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f550ff2859d42d020d11041082c24f5820af0a01adc954f2aa08650b5283694190a1e8529cc820fc186e499921c099e0472b2085b062d8296c1a16170b044585b2c2c761f3b0f0d826ec18361edb2f6a82f9418da0ad504ca87a5491aa085caf6ac24743ffe6079374482b1419d2399710cb96d94eeaa48d5057e822f4132a0cbd055e87d7415aa5eb905718290c1bca16b30f9e8c75c14f60ba6a46ac347419ba0add0b6e8c4c412261f350fd9826d4bd7177558400827c4123a08d30669825b43cda0b09161e878cc2d0209730ff282acc15aa1e4304ca8cd5c10ba08dd0fae5e5564ffa289b1d1b90484186e49992ec28e56414b656610445823bc11960ac5067485bc4432e09d10f7c8338c73ad7255be4a82194c4ab395933c09a102f8ab08d30fbe91154ff2a0d17056b92154186d4455846987c3c19be083f242ac7fcc3d0a289b2a5096b94686d7f95840090254a73242950fc783404113a1f4f060787fccb4420aa70f53829ec1af61fe70ffd82f9c1be208d306699761472b225eb1db58216c14b616530f2985b541a16088b045185a8c3d2a0d4b0f9d8232c3c660af104b98378c15660db10f2185b24eb321f88a14adb254f92b5fe52bf2572569d8208cab64ac5bfc12de1ff335b28a26cacc2161d11189a2562daa1ed5040087f941b2a1680a04ac234c3f725a99248a82e74163a16d30b7f87fcc3d0a289b1b2d87d2c11960ccb056585c2c11160a8b0f45830ec14b60a1b0b9d878743daa1e5306868598a922b6c152d1082a9c3d4e09a7053d835ec16f608470ffd82f9c3f0e17b906f88334cf02a5d850b32833a411f20cf906988338cf2016c15b7f29e052982b5fe53a0aca26c6cb65c8131328232af02b4385056296884154e1ea7053d835ec2e8e1ffb3a5057f96134a5be4b7f2c2c94124a0d2529f255f9651365c8106858256cbac15be585f985fcc2f4a0c65233254f961be20cd32d1082a9c3d4e0a7b06bd87a1c3ff6168705f387e243f320ab33a7291814f1ca56e52972822743e9e1ff305f28edac3da956e584328db84464546e58bc995592f5cb1f190fae56b96f1ca52e4b572c2b54c6ca085ab972c7bb4601152e5987e89bf42de236e10f0e820c4161a52c0ba72c2f847ab154e5bc7285bc2c9cb0add3ab287c32f1cb174b04658342c11161f3b052d8b6c4688d40e58b658372c1a161e8b042d85aec5b62161cb3b2c279c16f61f0704cc56d96532e0de6b5b2c787451365660b9b2c2a14190a0baeb1b2c342c2d7a0c9b042e82b74c58275658f4a8bc5aaacb0c0d0b4896594a1217965867491092b2cb0b1d34545a596de124698a4b2c334c3c3a406104368ba4412e60ab304b18790c1b8a1e72ab32c5b9c7b921ef8a332c234c3c6639b50f9d8342cb901726584b687bb45459626586858222c2d961f3b31985b19611a64ba50bce87e7410660c3306eb85f5c19ee16f705a785e7c17be0a9d059f823d4d74a3a973b22826fc11da1e950b0e8d98462616ba5a4a282002974b0801326287e942d4a0da52f52826141b2e0cb706878587c113e169f068f85b3c11ea0a8533c093564dc4a41a58bd0826842d015ea5b152826a4122e163705878223c171e0c4f054785fdc150a5445047a9f892c54b59c505ba9dc942f6e0a57048f878fc147e0bb706e78297c2cae0a850642831bc3dde36d50fb1984642e321f193c12948a2ee4b09f13d92828242c125b98bd92c2a14190a6d25050b878dc156e0db70b3b82ddcfc4a0936b692d3894ac4a69250bb287c3c143e0cdf3f128273ad24b7a25068b82e5c18ae0ad70b8b9f896cf024d593712d6ee410014e2584f887824a7a156258be79ba045e3a165abd12c27c411a677c50681900946d2e1f850567833bc2f5e374d308c87d8c3cd217192212d712413317825848e87cb44e2e39351fc88c43cda921f5ca012c20043eca08e5060f8dc6c15a977c5bde28307c3ebe764515e15ef16948a73c53b229ba24157d73c5b3c093564ec8a75c4a1e2c20042d0244c10bca82af4626175c584009ba2472b20bcf0b479aee2b38b7b59256285edc14be165705428321418de1eef1b6a8fdacf9120de705f3829ec1af60d0704bd91802958b08f531628355cf1b162c5a3ac9a564b6b17cc584008234c1b3a0b9d0b198235ca28964c58400827c4be8a0b510ba8828242c12097705db833c411ea79d8afa2c27c411a653450b5687ab41aae0a3f0be78307411ea165b3c6c8bc72a68b08010469985141b3a0b9d04418320c15061633046b878fc105e08f528bc925162f4209a128a2d0e042d01614584f8959143c120a57047a91d64a7a1764586819c2c2ac8b6245048782b3c123e08f534ac95962948b0d0338589ba24163d6245ba2299112848b16b504b6879b4161264d90f195d11616ea5b58aa22c23d4b6b16445ac228323ca70a0bf6ac22c2004ff0a1f6504728317c11ea3a9b056a5fe16e70a093704e785b3c1b9e17f70b8b823d48d320bcf06819c2c4752d738585ba98e12a70b08f531c2cd6f46fe14385948182dd4bb0b16912fac5b616100209f13f428220419020b510b04825dc19ee09f705db87fcc3d0a2043182b5fa1611a65c8504198375c17fe1ff30f428a61c12760d3b0b9d8342c11161e8b0b658296c1596251aae42d7814191e0c5f0f9f8295c3c7e0a3f06e787fcc3d0a289b12f58200411a63959042d8316c14b60d0b0b858222c1a9616cb05f585c6c3e761e4b04f58786c187608cb15f585bc4c61256d91d2e828043dc20b4118738e25c2d6a1e6d0f199c6643dc60d730b2a825d2bc0b09f123028242411ae08370ff98b1aa8c0b080104f88234cf732737904d4836a42f521fa9068b8343c3f1e1e010680822743d3a1f4f05fb87fcc3d0a25eb1cac8216c18b60a5b068585c2c11160d4b0b6585c6c2c761f3b0f25826ac2cd60c3b04dd8232c183616f10578973e43efa61f90b1882fc42e8a09e10f2c85e0c3c66719906f18278c1b6161f984f88234c128a0bd104bc9876416121f930f198272411625eb90b0785d0c1986) (ReplayFast.packedGroup 6 0x699dbb4e826142c3e089f0b4f85a44a1217e9d8ff987a14d75a5ae523765da761802091d2f0e826a410d20c690b3482c3c111e0b8f0bc78313c181a771d06f987fcc134a086506328b6c4de1246612df28233c3e761e8f050787df41a161f2d0ba58b8dc90c1771dba8e87df4d75a08cf054c8782c1a0e1f07053d82dec1bce09e7368e9ba243d1d6d1d866987cb46141751db57691bb4119e7415054283214141e3cd50fb19a4841a0609e7160482a62bc3b09f104699fbb4155a1ead04d6836b42eae167704c78257c16be17bf37408216c18b60a5b0b2d8342c2e16088b05458242c1736095b04cd830ec11960c1b0525987b4f3da68410fbe9048416fe1e0b39f6822fc3e5a271711308afd4d8c973ed860082474df6243c52724837bcc2320841135b85c643e3208dd1c005e7b6ce1a41212dda99904676e0a853d36587b610ca0c6518ce5fbb6a75a0d8f0f8f8357c10fe74ed392a59bb610ca5fe4a376c234c3d0a54a1161b5abb610024bad333687b542daa088b05ca85e543e160b5b29c05d3b63ffe1f7d35d685dfc3c16406d2d3696b94f1ca36e1325685a941b4a0c8526568216c18b60a5b068585c2c1116163b0f9d8786c133609bb0f6d955b418da0be5246a82b542d7a0afcaab6d15b417ca0ad4a2b6c20043ffe1f550b5e85e5415fa1681056e820c411e21e4d05465b9b63c3a161d0536859b4df81666d84e58296c8a817a6d866e97b02b4db406d3744832fc3e5a4d5933c08e56414b6088b0465981b43f4a16a506d282a14dc4a1e6f0fe787d8c19d267650fa9581b6acc25baca036c219418ca2db13784919843e760cbf068587cb42e965bad971b97182d75b1e85219652eb63fd65531060d54eb6100265ad0fb282394183e1f5f056a87facc4ca0c1ab2d6c30041be27fcd066885b443c6e0ab705bb962b43f4a08650b5283694150a1e85059b837dc3c163ed5312a90ab4ee4a0ce9243087cb4f15942ad9b7099e0417ca6ae51edb532b63c3a161d0b769cb92c95b1f0b18c094d02f15b6e89043b562b6d2ca0877260a87df4865a0df70f0587cb48e5a0c65144d9931472b25661301651cb6985a0d0b0ba587fac10b64d590578974b42de1432d8ff98e8dc82415d2d8400830d4cf02412106fb938b42d020ab10b58858843e6e0877056a82a4c3e5a0de50ba99050445994e2d840082d043c821fd1056a82cdc2d7a085d1cac833742f4a6f0938d0821dc126e1f2d2016530b612b61f3b20908b6c41bee46990f05821dc3e5a62452f30980b6166e402d867492182ff9b09f10469986d41b0a0b850bc287e14172e090f050f8327c2fe2080904e99fa341be61ff30432831943f3e0d03352695b3441b6090b068587e2c1a560a6b0ff5820ec81821ed531e08dfc42fca1f69190655b36e19a090b0b458342c3d161f8b0695829ac3fd6083b0bad90304c78278cd056a85af410ba0add0f6e825e2f19b16dd0fd18dfc43ed20978b866c30d4100216912a269c5342d021fe5206087d8415aa0d0b062885af41a9617ab04ad8212c1896085d0b858222c19ba1e1b0465832d415e20db504da87a541bb20db134ba834bae29b674128c68342c15aa17ab04b58256c2dba085d141f87af4197a4a7504ec834bad49b484d04858342c3f161feb042d8214418da0be5040e821d415a9544d860d8286c11160a8b06258332c6339484d863682f9441b67d8d056a87fac10360a1b068585c2c15160c9b04cd830ec199616f13e80830c43fea6641056e8218afb1b08010f4a836542d0208310b7885d2c3e960d0b0b858326c13361ff504465463610020c210b108d562fd1b1fff298687e94150a0c850f4285ebc19de1f9f0f058340cbe1a085b062d8296c1a16170b04458326c12b6099b060d87b6cd082608d063682f9415aa16bd327282bf2c11b61193d1287d8cae195f0d9edb984643ec662a52b86c5c64f2c9670d840087b542daa0c15040a85a043f2a085ca986c30d4b76a16911bce82ce42e720d2f0567993d4a41a17930f058340c94ea5b7504fc9a1043c3a161d3306907d419960a8b050d8cc6cbf01660d84858342c3f161feb0f6a85b54166a2f8aa906c7e7c8242340b0f0e916d493ea0af10b7885cc413a265f52d1082a9c2d4e09a7053d879ec16f6084706a387e1cfbea0cef0492824643e0a16e30b29834ec1676088b05458312c143667b50f6a5f7d613f2203f0bdc85ebc158a0ce9047c597d6d3ea091930948f404e9e969f5a0fa833ba93eb0ccb05458286c66366298a0fac200418020af10b78880fc156209d10bd785a04158a0ce904208df8c14f60c7b0bc387e042f720d19047c8f8dc153174f5848c984a4853164f584008256c2eb60d0b0f4587e2c2e961feb042d85a2c15e21e1d0b0e99ed415aa1621043a85a043ec21790adbac7ffc3f3e1e0b253a9a5d41a16174b056d9b1d4df620b0b058f85c2ca4ea0d6b046e8a0fc15f969758f95825ac12b6283f042e823742fca5275058f9bec43d620ccb040282a2c2c320a1b0bca82b5294eb0cef048c98462a4eb091d0f9689c5c3eba1ec31f015b1d610021f8b0ba5829ac3fd6085b057885bc43c3a161d33da82b542c420d4d0b4082c7c1a821f2d21a48afd43ea567b5840087f94166a3a30addac200417ca3db7042d8296c1a16088b04858232c18360af10b7882b54cb6b083110cd516d61216168b068587a2c3fd6175b1aa19f202c36b08d33e9a837cc3c163d0106f382f9c14f60d7b0683825ec3d4e5cb5325a8220c15060ad7066f8cedcf6695cb58f4294e64107e0c372d1091802c96b289b1d1b9fcd4bac25ae539ec87df4107e0c371ff8981e2fe6b0d170f87822743e9e6b351db587b5417ca7b35b6c2968847fe16b358fbe918047fe20c0f2302830c4a9c97d35a3729f154ca6a1f4f0ff985a44752d65358469900d411060c83054185bfc3fe61e85144d9d8d46cb60ccb05458286cd129763584009f9e41a9616cb0b8d950d4b86a088b04658306c15aa0d9533408da9ab86b09f1048d8296c5b4e1f34aa1ac200413e2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4da30fe887d843ef217910ba08cdc29b4708010b4087da43ef25ce10b38828642c0969a3840082474557a1f610b408345413820a550f9a89104176a0c7d040c82a641a0e5aa3853d82a9c1bce75190fae54a8e13e208d32e91833d41ae21e71126f9d28e12160b0b0f858342c2e16088b05e58216c2c5609cb065d95c8c3c661e6d050e87bb4431a0b08ab91c27c42dda0a1d04b682c243c227ec0a591c2004bdb20c410b2085ad286470c9b0bfa89702ba4724df3691c33d49ab14d2384008785c146e090f04c787e3c129e1e010680822743d3a1f4f19e687a1419ea25eb36219188c958556238f3687acc3e69462384f88234c3ffe3959042d8316c14b60d0b0b858222c1a9616cb05f585c6c2fb6163b0f9d8792c13d61e1b061d87b6c1a2a16fd0f298594c978609e30f1985a8c3cda1eb31d2e85ad419e20ce11acd52f0e11a6165537619e70c2d461e3306b982dcc1bc64b4304ba833c43c220db0bce1c234c2cc60ad30f3687acc1b660d132a408e9742ff20cf0b761c234c13220d91059c8d1cc12ea2ad10b76968c42d694ac3846987ffc2de23dfd1cac82ce410b60c5b052d8342c2e16088b0b6582fac2e3617db0f9d8792c13d61e1b061d87b6c1a2a16fd0f298594c68e67d430b2a92d0c74ba1eb30b3152d0e13e20bd10b5182c2461663a2cbea1c27c411a638af04f18ba4416121e3306708fc12f28708d304f182f8c3c660ca3042e5450e2fda1f15057187be4188e0a470b238791c3cf60d7b05bd87dec3e8e17c705b387c9c3f4e1e27195a8c434f8920c4cb621d72542e954c438b1698c0c4c51544384659d60ac887175938d85110e13e216cb23808f1d2d087091d0ffe8780c3eb950438fd892e0ac08708d30f0e8a4442c395f839e808379c17ce0a7b06bd8341c3d4e4600bdc1c2cb413ed5b83944d8d6f4d3054b8386c99ff02e70708d30bd982ecc3e694383bbde82142fb070cf51e21999f48452319cbac1c58b4c61155838fba89344f5025683144d9a60e72b2498384008316c14b63089187e85c2c111640e50f258232ce25156838fd28f7f2cd071f2d061f51a0e7a027a83aa588e802b5074d5932be5aa0e3fd60c1b3941c342c11160a5b2f8150a0e47d616d506ca9fef2d907095b283882d6ae907678126ac9a1043c3a161d1b858342c3fd67f80b841ca7ac44ed50838fe292f02c107095f0faf8277cde055f038bba9a172de0742012781c7dd47bf9770384698794c2ca60aa310965ec0e3eea4cacad81c5f44d3816b038fba944c2960734db23be5cc0e7886667d39be58c0e185a33cd11e68f7347d3a40fd0606927f4bbfa1eb9061a9e00c4e3a4e031e808379c17ce0a7b06bd82b1c3d4e3228a701c2cb42dfe1f9f045482dd4f806269f05118308c14861e4316e69d3f419a57c03866989a7c14460c2305218790c167274fd06d75e00e19520cf50596827dc2dfe0bff0fcf85ce415c20c01134f8df341b5e4bfd05118308c413a0a7b05639a3f297fb3d0106f382f9c14f60d7b04bd8a37abbfb0b2d042f5b7f64d3e53a1267e82b1c14f60de725108f404e3fa0c22a4fec2cb42efd71fda67e82b1c2d8e1ec7053d879ec1af60c7b067d85fec168e0927045382a9c10ce1e6706f38827411f616270b938599c118e3458a67ecc984c9f974fd84e18e9baa9fb0ae11be6593f664525ba10f538b37c3ca168fd841a8c8a43faa0895150e8369a81fb0b2d06fb5fdf6165a0c36afbecb9f494621f632b325ddf62c5a0abeabbecf10c10ca34daa3bec9344ccfa567cadbec2b1c789a3d88a5bed4df413e1737d8f42959f2a6fb1f8b05258342c151616cb0b2d878746d76161caabeda1f41001657d84009e9f413e1797d92be932b2b2fb09f1188e8f1f43f161e1d39328587282fb0cad21c85f9f63f160a4b068582a2c2cb63446ab3ecd6f46339667d8ba58b14411957a7da11488dc410a20c510fb085a0410220b090b65903941a16085b192887872a8fb2a9706b385d9c14f60d7b1b5a5a1f610a25b3106285c1f63c3a161d1d04827c280fb23b52b185fef610021681042e90484e70177bdb2208cc72af7b1eb90f2759ef63d721fff0b2787a7c2dbe0c7f0f9c832e43d5e0a2f2920908a4ac616dbd8fff9b7742bfe09d7047b8593c3c9e1e9f04cf85b7c3dbe0c7f053f87dfc11fe7e9d0eff942442d72091d379e87df42c0617fd0fae82a9c3d4e0a7b06bd82b9c17ce7021337687ffcd5da1ebf0f96982f416de1f6305a982a4c2fde0c852bf2582f6150a289b2b3096174b9016f3d8fff9e4f41be6702106f382f9cb6ca0a7b06bd8341c12f61ea70f4c93f44b402310f1cd887abc2fde0b6f39b2931c4145d793d8fff93f7410ca0a85064282dbc2fde743d063d825ec2ef60a7b06bd87dec1a0e1747057387fec17ce0da71c8d8334c3ec6618906a982a643e2609051f605d0f63ffe7fdd0f5f934c4975a666d35768222c3e160d9b0f6d955b4dd117fdd8f969cf72bfbb0999188787a629fbb1fff34b287afc3e5a3f9139ee82dbc9cc20c6523305cf765cfa4a3104f399d9416f6310f35f05b7763d72659d20ee9c774d3ba6edd046f8377cd33969dd8f81833fcd33971dd84c282a7c173e769ca0eec5c3c149e174f3b4e5bb76cdba0d0f04278353cbc3966dd848e8334cfd3a435d34ce82d74164617230f9187f5c3dee17ff0f058340c1aa60ae704f399d9414f60b7b063d8249c3e0e1e9929ae9a5941b7e1f2d3dae87dbc9ab256612f308319472b17b5d86008ebfc3dd217cd0f9087e02a6bb0a8506429788286bb091d0669835742d061e830b6b85ddc3dfe1e0b068187f0c1ace1767053d835ec18f617070f73826643d321e69040c9c17494ba0a850642835bc59620beea52eda5942d7e1f2d0fa985d4c3ec60a9306b782fbc8cc2289b2b30880fc2e96585d86859a1762d961f3b25c05c17618ca1ea505d287e94513669650b5f87cb43ea61753045187d8c2dc60a9306b782fbc407e174b0fa58342c2e1616cb04b5859ac2c0a385d0fbc59676171e089f0fdf879fcbc39) (ReplayFast.packedGroup 6 0x2d1b0b0e85bf43d9608ed0b298794c2e1616630f1d880fc1a2577cb8400827c411a672cb0b5687ab41b5a0d57063b87b4c16fe0cf511e69ba043d0a085b062d8296c2cb60d0b0b858222c1516090b0b8d8786c17b608cb05258937c15e2319d11db96b2c3d221f61126485a02b5971fff055a89dc4116972cba7a587e942d4a0da50f42827dc17fe08373a65c33d4be96177105b8825c4623a1f8b04258342c2e1644430be5825b47d195f4bb6918937c7bf94f4b84699352c3c46092306eb833dc2e3a0a9d05ff8f8b419ea0b2d06858a61c121624df282c5352e100209f124a582d442ea27b830678833d4f3b1494b8400827c411a6648b0630829842cc216010480820dc7d3a0cf52c258587410b60a5b06858222c2e36095b0f9d834ecb8970a750f3a9b62c1b7a0d73042e9112e14a60add0b295612e3ffe08ed0b769b62c3e7608bb068585c2c3f161eeb0b0d8216c1bb617eb0f8d87f6c3f221e1d0b9c82ce43cda222d068e9f62e158616550b3a5b62e11a61e3330e8879b418b6170b04f58786c156a08b506c183452a317161d042d8342c4a6d7e8b846987e2c14960d0b054587cec2cb63fc2a345c5e443f160c4b05258342c11160a8b04658596c15e21e1d0b0e879b4169a0d4d21915922ea546588b067a96e0ab117080104f8830b42c5a26290596833d4fefa76d31d8e9baccfb661f6d0f7685bb4f8160b090b658272c1a16088b0fc58592c2e961f0b11db8c4744e3a0b390562833a41b5e760b0bc887d842d0216310fb882ac4103e7e93048c8fe04ea31760b8400830043d220a11155e85a041306084121d9829ec18f63c1d0fc05f02e10020ce12ff98242c3e160d0b044587e2c17961eeb0b0d832ec623a17911db888534174a68b0aff9c2004123a7d733d7988edc623a1791138e87a94174a0b39050885ed4158a0ce906d785a041ba21e4905e585f2c10560d0b0b8582a2c1a96086b04b587d2c1a3609b90fb882ad41b62098306028cd5c876608192d515ebce100208d30fc58212c1a16170b05c58256c3e7617cb04f58786c187609bb0f19823143c9209d10b38837442d02214d37b9821741b066bc10b5a5bdce1a3a0a55053182484db420c19050c89c741b5e081f3f4982b1419d2092528a15f5ce100208d30b719e9cc3f16084b068585c2c1716163b0f9d85f2c13d61e1b0509878cc3f7a17bd0462879242ce20dd10b408853412417a73840083004476e311d0bc889c74174a0b39050885ed4158a0ce906d785a0410820dd10f2482f2c2f96082b068585c2c151616cb0b1d87d2c1a363293050987dc4156a0de5045e85cc4130643b3053d831ecdb223846a1d9c359c6b0d7db384009378c143a0ce1042d8316c2cb63c7d068585c2c15160ba5048585f2c14961e490bc88374466396eb38400827c411a61e6d04b687fb4bda667332bf185dcc1ae60d0b0fc588edc623a271d059c836bcc1667413058487b2c2e161f1b3609828442d020841110e582ce13e20b0b0f8585c2c11161f1b04e591c04d825673384f8978cc16121e1124198242c1616168b068585c2c3d161f8b069587d6c15b6083b0f8d85d6c476e179106319b04c2e6a1f61059a87d0c2ed23496af19c5b2c3d9609cb068585c2c11161f8b0455835ac10f60c6b05ad88edc623a09b9138e87a9416721f7306d787d0c10ba08dd3f498301499821618a419c20043c221e2538e987e2c10960c4b05258342c2e16088b054585b2c17d6171b04ad87cec8886333d2f5c8362c2cb61671045885a0419861f4306d78217411ba39dd3f49916844e3971d391db8c4744e3a0b3935c9836babda70801046987ffca5a576d384008234c3ffe71e33c499e78c9bc66f1327a994b4e3c662e910f9d822ec19761e11068585c2c11161f8b0f8d87f6c3e16311d0bc89b04c16721f61049a82b0c2d020a55053a53d4e13e24153048582c2c3e16168b068585c2c11161e8b0fc58216c2c56087b04e585d6c476e311d058495c8c4e3a1ea5059c822c43ee60daf0fa19ff44fd2541538400827c4ed260d0b04c587e2c2e961f5b056d88edc623a6b31138e87a9416720daf35c982c243d9609cb0b858222c1ad6087b05ad87dcc3e86085d046e9fa4cbf2616810fe887d8476795f93850882ac4998217910fb8829e418f21735059a828f2d72708010f0885e443ec209350b408c0f4487a1f3104458df6416d6092b05458226cd8260a750fa18788410ba1605046e9fa4e103e5e938492824649d273f813c4c5da4e100209f10b65828ac12b61f3b0584878443c4a2e9d222197ae42d02385d0fa187d8410ba1791048a82da454e978938469825b41a8a2cdd05e585f2c1a16170b0f9d8316cf1616f1384f88234cf3c64de32bf18342c3f16174b05358c4743d4a0ba5348982c2c3e16170b044587c6c13960cbb0584878cc3c220d7336095a44e100209f104699d04c5d220b0906b987b2c1396170b044582d2c3e360b5b3609828442d021fd10fb8836c410260bf9042e82da43cf16c138bc8824d43ce9741384008234c3c2217910fb0824d42d021f311bec858ac1256170b0545822ec11361e3306b9879d2afc709f1046985b2c14560beb0b8d87cec16121e330f08835cc5d3a09750bde859529bc70a1d042d8342c121616cb30b15e78e13e208d30f7685bb4552171e38400827c411a60ad30f3682d149ec60d0b0ba582f2c14d6085b3d318b374143a1eed058487b2c1396170b044585e2c3c761f0b05098784c3f7a17bd387185a0414220ab104905c38e11a61fd10fb087dc4557a0bf90f59835e29ec7080104698242c2d96616305e88338459ba17cb0fe5820ac2e16088b05458212c18b61e6b068d85e44143a17b505088ca4c156a16810ba087acc3ef161638400827c416121eed1f9e828743ec23c7d0b4087a9458797a6384f887e2c17960d2b053587bac2c36085b056d88edc623a0a1d359889c743d4a0b390f76836bc59ba0b090f658272c2e16088b06b58336c3e160b5b23d1821741b062d3ca3d1c200411a608bd068e9a68c3d66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x293eb743d3c0c9d0f0bf304d285e9410ca3dbea343c8edc19ea7470ad43c7ffc13321e992fee93f44b4020b6f0bf79cd9498e21eaea643c30041a0e0ac7143f826643d3208350fea8369c2d820ca117285821e13321e9904f49eb92be0f0c01048e8334c3c164a070434831a414d2170f0bc78293c2e9e1e5d0f5c82a641a0e0b070b8387c1c14f61e7b06bd82dec1b0e0de70b3385d9c13ce0a2306119e81c2c860ab3047985bcc46ee17530407830b4d6057a07866982d0c10e65ffaa503c3004123a6ffb0b7287b943c3e175f056f85f7c3d720cad066983754158e1ec704e39201e14f60d7b05bd8379c2ece09e71bbf57fee195a1f52b7fdc247419a671fb0b4187a0c2dae1777052e85f0c3d720d6705b385d9c14f61e7b06bd831ec120e17070f6382664195a79fb860087f54106a3aff27105c7ee123a0cd335bd82c8c2e461fd70f7b859741a661eb9349082b9c2dce1ee704f3829ec3cf60d7b05bd831ec120e16670bb387c1c138e0a2304cc82d0ca6ba70fb061699eecb97570fb8fea820d475fe17150ff45fdee476e0ae13f5d9d2a478fa1f8b21148c8b448297b7b91db830b484516b7b86f8831c4acf6086506d282a14ccf6517b20bd82e24152e1eb905ba82b847bfa0c2d3e008df3413063f82a8bdc3004e4f60df0a0bdc7ae4dcf57e7bb581833d4a9f96e7bbb3d830b48721767b867a97d2aacf75a7b333dc7d5c3cee7a7b8f5c905f2b4f70c0106f8971ece4f70cd10f68826243e121eb9104f571eec0f6647b3ec1830b43d722cfeb23dc5e5c3d7216913ec8829ec18f65cbb061693642c0f70cf53a54501ee4dfa4cbabfddc214418a21e11050885d8411c22a40b3dddbc24195a6682bdddc7ffc3c9e1e0b046752eee2dea5280b9ddc2a9c1bce2c7eb1ddc28c4783543bb848e966ec8576702106f382f9c14f60d7b056387a9c575959bb848e82b9c13ce0a7b05bd82a9c138e2bacbf5dc200413e21f3b065d85aec1a16088b0f4587e2c3e160dcb042888dc418a23e1d058450aee44c2261d368e572ee3eea58bab65dcacd419a54cbb987e9ec0ae977091d049382a9c644217ccbc5dc3514938158bb944d91df2d177080104f88b78c16120a1d04088dcd410b55f3b988e8200413e21f8b04258312c1a16170b04458242c2d960a2b0be58232c9a763bd506a28d37475194d3b8f3682d1459ba40b0b29dc30041be21e6106b08345c111216892dc1827c411a60cd30bf68a6844e2e2261057385b9c3dce09e7053d879ec1af60b7b06c38379c102e1607046387c1c3d5276db188e8f1f43f16084b05258342c2e160a8b048585b2c14560cab0f9d85f2c13560aeb34ed85c5c15c237cd044b82e646182242d0f19825cc2dda572305599f6cc12c6096d296882c24178608b12e3887a5ad3b708d33c18825cc3c661e6d30b18231459ba0a652fe882a5aedb71739059c85c5c535a0896bd6dd596cb9b60861068b8255c2c5a7e8b14e19356493055cdbb9ad858b43cae168f2a6dd7aa457ea36351fc892144441a085905538790c14f60d07103a8e804502208af040c85c64167209111edc827bc1a161fc513ec5cd6e100209f136ad8318414c2468b0f2b5b56e9ab25ea915fa8d8d47bfa1f53055387a9c16721f63053d835ec1a0e1fe705f38e80492ca1ff72b30824baacb7080104f88234c16a217510fdb87dc42c5a174b1c118232a84b7080104f89be6ceb360b510ba8823442c2e5ea9268d8afd43f6e17530b16823b42dc60cf10666898442e956f9b8400827c410c20c61053097aa49a362bf51b1a8795c154e162d3f45829ec3f220d07059c8e8043e2d759b8400827c411a616a106d09426c2c5a0d710f389fa6c1a2e74a30b405fa6e1002709b0b408242c16161f0b068585c2c1116085b0f5d858ac13960cbb046997aa49a362bf51fc887d4c90a208a30fb195c8c13060a6f0f19879b44a39709ba68d85a3aa1370801369185a041b521fa9068b97aa49a362bf50fa985d4c2d1e08a30fb185b8cccda08ed06078222ca3161e6b053882de29a375ea915fa904c2aa372bf51d009e1646c69791b8400827c416065eeb0fb28239419ca1f97062b87adc183e095f0faf8277c3e3a169d0fef8f7343d0a0cf53621908a44bd64feb11db82bc4c1061ecf059c8e5642e5e085b062d935ac1a16170b0b7785b2c3c3608b10584825b419c208b4a7f5c7ffc72b2085b062d8296c3cb60d0b0b858222c3d1616cb0b8d85f6c3e761e1b0f6d85bac2dfa16530f29987ac11a66ec305329ce0ce3d71e3306b98cd82c3d708d30bb9968c47eb95eeb84f88234c9a46592b06c282e142f0a099705cb822dc193e0d9f0bf88274c2fa61f9f067a82cb43d0a726b0b508937c12160b0b0b458342c2e161e8b053587dac10b6093b0455835ac2eb622c90b0e85ce416721f6d0567834bc9ad60cef20d585864100a1eb1058f85cb48ad54d6b8492824647f0275192749515ae10ba1619046e9c5acbd260ceeb8b5c2474100a0c050b98829c42dc64a6b0bd7833a413320d07053d8249c154e37710fe6529ae13460d78b935cde742e720b390567834bce9ea0cef24358587410b60a5b06858222c121608cb32fa521ae100208ed37558242c1616168b068585c2c3d161f8b0ba5829ac2c36085b049d835ac2fd61f1b0fed85d6c2de20af10f0e82ac48356085d28d585e442f6a342d38d598f041682432ab8d5c268c12f151ab8f48824d4bd5541ab8bf18a0fc2ca55eab8fff9f62add5708010fff997d42e961f4b046582b2c1a16170b044587a2c12d6171b04ad85f6c2cd61e1b05ed830ec18960a5b0b9d93cac3c3a1e910fb0824d42d024cc1055885f8c100a0ac31e6e53cae10021791050885ed42d026d2b38cc9d3d419de17e3042e8245486570cb5066e827743ca56d2b840087ffc3fa20d790f3c8268c2e822c2cac95c27c411a677cb04ce828cc11ae0977058e832742da60dd30b7f82cb43d0a0cf521c08937ca0b2742b068585b2c2e3626bd0584825b4fb6630890f0e5d0ae3ffe174b042d82b6c1076) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c7786db9346a98ef17d70b7b9346aa8ef0d170f1b87ae4e1357877afdb87ae4a0ee487785cb82b5c9f6d5077bfdb93edc156e4d1abfdbc2ddc9a355fb78bab859dcee6d4fb7b75b87e9410ca16a506d287ae4976e08613a6552ede18020df10bf683214150a4d1b056885b443da20a89059b87cdc5cfa0a93251882b9c14f6094704938229c2e0a0bcd059282fb2dd6f6f372b9b830d43d720cf5395b51ade3d36099b068585c2c18b6685cb95bc31c4a96e24df3691932dc18020d812d1b532de9a36295913f4552de8c6e0c0106f89346c85762959066887b443e1216e70f3d8d0243e2a77e0b79bc2184142e77378f5c9346aae6f0c0106f8830d43d724e37066882b443da21f09369b58cde3c5a4d59126f9c8dcc26d6d37848e9e184534242bb0fe182b9c2dce0a7b0f3d8d02413aa1e3d3a5d584de18da1e2d0f0e9356484524982a71bd346c19ea5a370638918de2d227237329d568de49be6d230f169b0dae46f0bf30bf9826942f4a0c6521188c5f2d86f425b126f826942f4a73d6b21bc3034b3ae0c2d0f5c940dc1a5a17b6b81bc34b418bd5037b3eb834b41a3d40378b9c96a5c2d9e0d0715fa829ec154e2260b3ebdef5c1a5a173ebdebd6244bbae0d03069694f5ae7af0c651cda54f5e2c5a0c3f36eb8a564f9115dd786968595adbaf0de705f3829ec1af60ae70f53910c4857559d7ac6b87ae4a3ae1fa10b9f5475ef6b24ed7376b828fc2eea5e96b76bc7dd4edad4ed78fd082cfaedaf7cd723ac9cb5acdaf0cbb34cb51b5e3fca0c41066a82af484ae4244b96bda5643f420c8f0f1f9f1c2f9af08010fb2823943f2e0c1f0faf87c742d3a4997062f5635e9eae1f970f5b8257c3ebe09df06ef8317c3d720af52b4b53d5e96ae0c8f0f1f8247c147e0a5705db82cfcab054b5784f89f55c14121609057a96e62faaf08d322ab820cc1866171d057a85a44ee514557acab82bd49c495957857a9e45ad2af0b3930305255e15ea67bcb8abdf9f4f2fa0850b0abc7a5494ae0ad4bf2bc24443f215e57868385c1c14f60d7b05538d822ccaf438304005195e100216f132da82bc2d4af41a504005295e18da0be5262b5495e1a16090b258b5095e3ffe0cdd042e8f77415f94c5784008234c3ffe7201047687a5410b60c5b2072833541a16170b0b8d82e6c2fb6163b0f9d85f2c3c36099b061d826ec5b6248970b4082f041b8216cd04ba835cc157a0ac30f19821742c260ba3066e87f145ce277c0b4cbcb6c4ccd949978fff9aa0c19aa0afd056d9ca0c3db55e9786ab831dc2cfe78d934ce55a5ed33a0c5f06478247cab055a978b9c82ce42d9e3a01059754a5e1a0e17070f83829ec1af60b7b055385d9c13ce4b40b24bc5c1c3dce281104cc9a25ed7a2091ca44bc200413e208d30520831042d1a16b50f5982b74bd821e33042e98eec3e861fe3193b82c22962f64b104005cc5e10a20c51063688dc43ec21e1d2fe09a2ea9a2f1615042a82172aa2f08ed0f4a939246261791786969b6f2b22f091d066987ffc2eaa644706ba9105cd02e16830f41823fc3dfe1e0b0f5c87f0cfd763c7d3a5488edc15c2176730e887e2c1af60c2d068587b9cc12234d52e23835ba882f1fff1b6a82c0c3bfd68178fff9d39cbfce4fe70aff8793c14fe7466aff3c233c2ffe7966a7f3c782cdb8e7b7b060082474f3ce0869063487ae4e95223b7057082a643f161f07068582decc12209e72e238d354141d79e786008247419a67967059185c8c3fae09530f5c9d2a4476e0ae105738279c3f160a7b05bd8342c18f61f073048826bcb88e09990f4c87dbc3dd20d190fc05d39e1802091d046987ffc2dca09e50f6f820fc3c167ebb1e3e9d2a4476e0ae120e887e2c10960c2d068585c2c1956609104d582e64b88e242d0437878cc69aa1f630b7685b9c143a1e7b04368589c171979678fff9d19c3eae1e77053f85dfc3d721e0b3f5d8f1f4e95223b70570907443f160c2d068598244b88e1e6f1a6a82b9c13ce0a7b05bd831ec154e1f0723005d19e3ffe66a706f983594bb4e09d7047b8267c3bfe702106f382f9c14f60d7b0683825ec3d4e4fd12fee826643d321eaf05b796804128a17ef0fe282214736a407caed3c334c3c160c0b0b05830dc10be0df7055988edc15c20de705f387e2c14f60d7b06858341c12f61ea7304893f441b5d66a784f8837c411a60cd33d239ec9c188a0a4511db9faec15c27a811e3e9d2a43f16084b06168342c2e1616cb0515832acc12209ab05cc9711c485a1faf0f1985bb4ae467db30b988c0a46b817b27bc9385ae4195a1fff0bf687ae43e721eaf3581858b43d7e42bb0f73835ec3f8e0c3505fa5e49e3ffe5dc704eb823dc195a5e273d409feea824f6e4720a397f72bc4f1fff1fc8858b43d7e42bb05738279c14f60b7b055387c1c9fa25fdd04cc87a643d5e0b6f2d0082514150a17ef0fe28e6d4476a557cac13c200413e20a650fb5823ac1a16170b0b658256c3e7609ab23e3827843dc2223ca3e3c234c18b20959126a82e0c2f0616d9042e878cc10265eb8aee3db31cdb8f0c0106f88234c19a21ed13a548f7f415c23c7d11db9faec185a1f8b04258342c2e160cab3048826ac17325c47121682cdc3c6634d50fb185bb42dce0a1d0f3d821b42c4e1f8cb663c30041be2091d04698334cbd52096106b09d2a415c23c7d11db9faec7bfa1f8b0425830b41a16170b0655982441356089705cc9711c485a0a970f198d35412e616ed057385b9c143a0a7b0f3d821b41b0e0aa706f38205c15665599042182f0c69394147868387c1c14f66186b723c31ec12f60a7b06bd82b9c17ce2c7ebd23c7ffc3bfe085f06fb87ae42dea09f53fbd9d2a4f2355c4784a28fe0c505a0b830bc189bb2c88f1fff37c38233c107e0c370eff87bfc2ffe0b03262187dd4e9523dfcb7c3c7ffc6daa5f070aff8275c11ee1e4f04cf87b7c14fe08ff34c3837cc1aca702106f382f9c14f60d7b0683825ec3d4e28df061696a1ad30f1fff20c387ce4fcf61eaeb0c3ca0a4e7754187b743830b46662) (ReplayFast.packedGroup 6 0x17ad0fd682d5c3eae0a770f3b8363c3e3e0d5f043f825fc1afe51deacefc2664d12e1e98a4efc2dec3e0e4fd0a8efc234c3d72417d06ba832b49cbe162d065f9437c3f9e173927f382b846f9a24df0f388242c16161f0b068585c2c11161eab042d858ac13960aab065d82e645b62242d2b91878caa1bf0c0115fa85d4c44c20893055385a9c14f61e7b06838349c13321e991220832843e420dcca9afc247419a6519f0b1182c8c2e461f2305eb87f5c15ee1ef706a782e7c1bbe1e7f067f8597412ba0d330f999a97cdcbf1f75272fd08a4da4624df12688c47472b21fa524c15a97e185a0953057385b9c3dce09e7053d879ec1af60b7b063d8249c114e1e6704838589c2e4e17670f838271c2c5a0dbf06f885fb4186a759f0f5c82664a73e0bed049485c242f9a176d04ea82e32a73f0c0105e682734114209d50fc082b041099759f8f5c82664184679fb06e19667e180209990f4c834645259519f8400827c4bfee549f06a882d442ea20a090b048585c196e0977067b87edc2c5a7a7b06ba995a4195a0cf10f5c83214bd524bef0b9b5527e100209f1260f85c043e0208610630829842cc21e0904848285c1b2e08d706eb8795c2c5a1eb93a67835d42dea08ed3d0f832b466625ea92f688790c57ea0bc31b1a85d4c69aa0aa70b718325c14f60a850683881d43d323a010b8c87c5c2d2e0b390fe287ac43f2242310bd29462af43f0c6d29988216c18b60d0b0b8585c6c12b61e1b053a9345c11694c1fa9f785d5c2cee098f044f8257c117e162d280f97fbae03f2735126f5407e49be1f7504858db04dd015fef8fba9ba0414b6088b04659bec41bde1eb9065697aa497df277715fa9b2eaa7df09f104699c9bc130a0d850bc282e5c156e090f060f8367c163e162d0b4887ae4186a0cf53a77831943f4a1739059c82b3c1a5e7cef1e8b8216c14b64c8106858222c121608cb26b5907d494e97cef926f8242c1a16085b1e8b5d3bee99e08ed2eb78937c12160b0b06458342c2e160a8b05358216c2f36169b2998858742fea0865065697aa457ea34d50ba987d4c2f5e16e30451835e414e20cccaeb7c200478fa161d0432832b4bd5233312f688afd417861e431a6a8d8d43ea617af05538228c14f664c10683881d43fa2099904e0879a42d0250c121a45c9be1002782f0540836a43f520d170f1b8343c3f1e094f0f0083404113a1e9d0b47938bc3d72162d067a908a4d88665af063693abc18ca1ea505d2826441b226e6d042d8316c1a16170b0b6585f2c11da4daf0be8879229b5f09f10584832c4ef8165af865697aa457ea34d50fa98303c11460a85284d85e945b6209791b3a87cea9d5f09f10469831b411da46b729989039410b60c5b068585c2c2e360b9b0bed858ec3e761fbb0be58786c17b60c3b16d8904bc965e0bf10be8833843f2278bb0f2483694154a08c52b47878ccb59608630fda9dd04129a3d76a597c27c43ffe0b090f08832c43f2277c12b0782a942d4a1e25173b8209419e20ac30b09879d4c1820d35050698082825f09f105709d83c8e021f90a717c7ae42c5a09f1067a9b10c49a26fb11efe8a70c2c1e1fa5059c8216c715e16f10ffb8342c123216cb058485f44c231782fbb479a0bab05f0865391b5a0becf9e0c2d0b169ddf45452165f04ab85c7c3d722cff06ba85bd4a9b567cf84009793cb39e08e5067282b9418ae0db70faf8277c2d3a165f065687ae4a5ee0d75047691c3c49a22b60ace7c30041be27b4f049c831943f4a1739059c9bd3cb99e0d810f30825841ac20b890beb85c5c112e2ead06568a4a488c22a9706ba9eb6ab99f54cf3a6785adc82f974cf86568b3faa99f0d75144d8d6f4d30616f704df858bc195a08ed15fa8587469aa56610bb75bd3e15ae0b770b4f820bc155e0cad2a8d5ed3e11a64d4f044182a0c15ae0b770b4f832b4da9e1eb91e0f5b53e1aea4e76a6a7c234ccc9e0d753f278248c1a4609bf188e8f1f43f1672010685825b4e5817e4f92688f7f2bc9f724f0bce826fcb49e5c4f3327c7ae49d0e1f752cbe5693e1aea533110f18c3f2e49f704f06ce82afce89e6c4f2e27c7e94f6016c4f867a92df4e62d744f84328c3f4b6027d010ba58342c2d96171b2f805c13e1002458f2ec787d9419ca0ae50f8e95e3c18ca6082abc7c234c3ffe0cf5063691a1c5386666d12b08316c1116170b06cd8c042bb1f6f092ac787e9419ea5a82aac7cc3f419ea6e6ca2c7c597c80f61fa5043287dd4e2ad718fb7848307410b60a5b06858222c121616cb2a215da3e19ea528eab47c27c42d961f3b05848b6c42fa20c1d14c6833c2a51f08013e878239419ca0ae50faf8277c2d3a165f0b16823b481ca470f06858216c2c3a081d25c082fcc134a2e91045d832c43c22170b0b158df628e1f08d30fff85c6c173617db053a8bb843e9a09111c395f43e11a67a0f04918348c137e162d04f88937c12160b0b0f858342c2e16088b042d85e6c139660c10584825b4e401760f84f096c0aac1f09f1058482894ef817a0f861a8234cb01e08830541827c449be090b058587c2c1a16170b04458586c3e3609cb35408daf2b01f24df26ac830b45452162d0f5c8255c2e3e54daaffbc37c419a60a4d0456919dc130a08450b228365c2f2e0cb70b5b8343c2c3e089f0b4f85e7c19121e890659943dc91ee1eb9297b835d413ea5ef70b678afd444c20aa712dd8af62bdef0ae106388937cfb224d59053d8df3418f60aa7059788984469a4fd0a97bc2474a52e600121bb826642dce09e715fa879ec16f6090704e39e7ec2e7a0834a47bc24e4c1ee091ca87bc31c4baed60f7859c85ce4165e16cf1d008afd41a0e0b070ba9829ec3cf6089305538261c3eba0a430b7487d6286ef4c871e268d7fabaef1eb9201b9c5dca2ee7d91053d82a9cc92e0d7b0b038231c61617177ac8b85b3aa2ef09f5264394a5cc0020a7b05538ffc29cef764114de827c2acef0b3105f497df28cef54770f5c931dcc4ee1617062b85d5c90ed6277b63b9e1dc1aa24d1aae3bd95a419e1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1ce810c5cb4dbf990218400827c42eaad9c10630829842cc21e0904848245c1baeaf01046987a15ae0241211e61bcf042c3a085b052d8342c1116171b0f9d834ec3cea8dc106b98594be78316ed46e087cec11760d0b0b858586c10b6093b0f8d878743ca6165336ecbcd0410b98dc18469907443c660c5b052d879b42e16088b0f0d834ec56ee0ab4ece0c7ffdb182e1c154e0c2c3c3d3e73bf0fcf7c70618021fff05c0bfc0413ade1c18600824743ffebac10434831a42c6e170f05c785e3c149e1e4f05a785d3d5a82278326ac87ae45846753f352b9dc7375831fff6560827fc3eee0c7f5d2072b07ba8273bf4ea0827dd5a82278326acaf204cdae29c316118222c10b60c5b054d87e6c1a16170b0b6585c6c3c36a4c10f4a95afb4983080104f88234c11da1e9571a076306100209f10bc9b830416a2175105048582419ee90c18f42971dbc183ff41058782e3c169eb480ffa0c7ffd5e8209ff0f4f831fd1101af418469a5d0410660c330b4896d64752d9741e3a082a7c3f7eee80e3a0ead05330209850f8f82e7c3d72695932d66ad06dd027e99292b8216be68317e504ee833543d6a0cb4f1a0d295c2fea1f4d046682f048dae1680eea0dcefc16fd9d41b9df82ffbda8373bf0b7f6b5063ffeb541047baa4041bedb5418fff822a50a82e5418bc7829fd8a8373bf0bbf615063ffede41049c83594af7a1fff0f5c8267c11fe1fff0aff8275c3bfe1ebf5f20830b4115a6d232ddf6f906181ade00ef20c7ffd2b0287810aff8275c133e1edf047f877fc3d7ec44105ba908a5b482df015d20e3a04dcfdda418fff85d54882e08ad2e919a55c476e1eaf0517b3104b33e0c7b04bd85dec14f60d7b0fbd82b9c17ce0da75220731061a0e1f07053d82dec154e0de704f3a9106e0422660e220c7ffc185a0d2d0f168db55be02de0138108379c17ce0a7b06bd8341c12f61ea7146f93f4413321e994a0097f741aea1eaf0f3496804145e0b6f069c85fbce6ca09450fe28e6d4b04d8781df809cefdfe021eff041f8217d9701ab818674b0a0397031691067a9397c1a5a1e2d14819e46c882e3d0106f382f9c14f60d7b0683825ec3d4e94012fff878bc1b5e3ff52a7e656063ffe170f05278793c2e9e1e8f04679eeed120199818596822a4dcbda981867a98cdb93030be7155097e0be3030c01056387b1c1b8e0a7b06bd87dec18f617fb04fd8221c723634eaf740c24fc11eaf4814740c22a49ab26a56db40c30043d320999434085c643dd22800c340d821c1239fa818fff832e43e720cf50517b42043d5dca818f51bbc0315030be3042e8234c13c679430f198360c5139c281a3d082664bf065e56de40c7cec2d760d0b0f458216c1b96376114e17d20611ead480da40c23d51101d481e2408dd84e90627832090712062d9609cb06858222c3fd61f0b05ad8d50c82425dd8c440c32a4da464b1710157420615c242293f2b7820618da7082d040da10cbfb9c081968e8296b010373bf0f7f7fc06e77e0c36df80dcefc2ffddf018fffbec041a7def018b0a87c335e031fff5d8087b5b1e0308d3049d8e08c1a75d70184ad82d6c1a16088b042d832ecc3a1fb01b9df87cfb760373bf041b76c06c0861652cd80c7e2c14960d0b054587cec2cb641d0d980c5e4d5a02bd01788083004123a0869063482a637a030cd3068385c1c900e1f06d680c35d52a020ca939dfad4062c5a89010f4765406195273bf04d48245c2c6e0b0f044782e3c189e0b4f272f6a406180217817880624076202f10186549cefb62030c01048e821a418d20d037f0087ae41531fe01868398afc3e0dde018fff9cefc3dae1f770b2785b7c3dbe697f0b1687afcf2fe3f91215d96df415ce16e70f738279c14f61e7b06bd82dec2ff6178704a38249c154e0de706038311c2c4e17a7046387c1c3ffe0d2d069f9bffc16de0a857200a50061972597ef200c7ffc145e173904a29645c49be090b0f858e6d41a16088b04d282f2c3d561f6b041d87aec13960cbb2fff8ac143d5d5fff8f9c93f42dfff1fff0fb197bfc145e17392c8b9049c49be177106d085a8464521f39048587c2c1aea1eaf06858222c3f160bcb0f5587dac10761ebb065d8b6c415c220c90fc88584454815eff8600837c4158a56770fc082554cefe44ff267f85ee419f20af90bf4834c43f1217b10be68263487754cff848e87ec4c6fe0c991048513fe1be2091d0f32825949efe1f8904a48c43415f21f150bdc9410c3eb94f7f86f885ec414521fccb3bfc247419a608930b8987d7415660d430f8a8d8dac6ff0df10669985041a4a0b250fc482acc16da793132218f7aaf2ff0d2d1b6a565fe5fe21e98b4bfd748c3eea6e7f0baa9f9fc6daa767ebf3fc24e4aefa407eb73fc7ffcf22e0d3ebb3fc934466624c7f0fff82a9c3d4e0a7b06bd82b9c17ce42bb365d87afc2fde4d3137d8531fe3ffe412723df82dbc14f60a8506f392c0c66ee0b3904f39277c3d5d407f8fff832e4145e59172ddf53efed4ae7916bbdfc24742ffa16030fae51efe1a0e0ae72cef56efe3ffe0d3f258b9255ae77f0c01048e8782c9e7e17650b7287b9410ae09b70f878287c3c3e0b5f0baf8337c15be0bdf0bef87dd43d720d033a5f9eafc3cbe162d272f55afeaa2e0ad505f285fd2f57f4e5f06968297c2faa0ac704e398afe14f60b7b06f38279cda396cbf8b9c955f2997f4871352b5d2fe185a58bf06568297cd4ae65acac5fc242c3e160d0b04458216c13960cbb0f968b6c4f2821e5ea79fc247419a667df0f8185a0c3d060cd70b6b835dc2eee084f054f8237c3f7e0aff0681954fcb27d753f85f29855aaa7f1f750656824fc3f42663eac9fc7ae43f860d670bb3829ec1af60c7b0b8387b9c2ea61f530b718228c8c7d663fbc8b824fa8c7f1f75272f858b42d7e0a931a6a82fbce6ca0d6f04cc87a643cd2081937ef97f7c49be1e7106b88242c16160d0b0b85829ac1ad61f79055285812bfbf72372f9d5bf7e2e720b3906179667c2d5d67df86f88334cc86e1755048194d7c155a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c90dd28e6944186ac090cd28f09441aa21e3706db859dd24a21755061aa2c8324a317b76cf092c5d3e21c251de28832dc113e8f10de28fb144155a0a775d887b1470b22c8517a28bb245f921f451863b8263c12be6e81051f8216c14b60d0b04458242c12b60c1b209092c5c8505c85184f88234c2eaaec917e4885ab43d5a09ad06d6831dc131e1ff10f699ba042cde085b062d8296c2cb60d0b0b858222c1516090b0b8d82e6c3c9609eb0f0d82f6c11960d3b0525ad2454722ebe12a3e85f3c49be6cbed1c8fb64449be319d1bf89195cb5961e91053a7b646b256ae9104fa89add570217cf05c192c8c3e6a16f1048a858c30b2309f10469bb245f92216ad04d68263cdd020c5b052d8796c2e16088b0f458266c3db60d3b0b75830d520420a3f6b48a3a435d23c8212458822fb1d2316917d488f404bdd5d6918fff8368d95021e53052982af42df9fa9186f382f9d20220a7b06bd832bc1a0e097b0f5382ce413321e991ff8968042f9e508306f77f2461002ed110440a7246186ab720f648c7adc12bebb10e648c20043e020c356a486d24793023d00ea48c200413e217010484adc8389231fff0f4f82c0d1122099704878307c193ed8c1048f62246125a0c5f051f8295c123e1e3f0647a660381230d1705cb8315c2eae0ad77d8867c479e228f11718885edb9e23e3110b9f63c4776220d0f0b0f85a7c2f3ebc610bc987fcc186afb118596adc837623ed1106c78357c10fe097f62a085e4c3fe69d116e88b0c442c7de311b641904853dc1c311b641921c482424b174f70774462eaa9be0ce88c5e4c93f9ed118400bd8443eca08e5067287d7c13be1f1d0b4ead1842f261ff3670885d547b9a08d30fff87a144bd63959042d8316c14b60d0b0b858222c3e761e1b0f6d85bf43ca6165338f59588c11a5ce11862f9c0dd1dc1f611e108ae8454c22a1e10bc98a40b4c230b036d08b51842f2633ccdd08c26757bc1da1185969cefc17fea1e1262185bd50f0209a50bd28219418ca3cdf2c177084727c2abe1420887fcc134a17a5043283195da82d46121188e6d45b6216bb0f458372c49be6656c208e7f85da82d461061a93564d886b54114e18216c1a1616cb6ff0bd08320230de705f3829ec1af60d0704bd87a9cbffddfe18fd2bed833fc308010bc9b9f843f521f8f21149b10c4bd6c461269179f8611a69be104418320c1506bbe1858e83275edc19be1861aaec83d7c32efd25dd6af873a821ff376308222c13960a5b383e64f862eaa16914af0af78543c21ff37cf06f78611a60b9d04418320c15060b1d064ebb5042f261ff37b706578611a61f9d0fe9a75043fe6d8c0fcf0ca15c191e4e5eecf0c242c3e16168b06858222c3d16085b049d832ec2eb64121677068787a8c273bf05ffb7c0452064cbf36ee67b86d9064871354190a0b9dc3db010f2963b863f426ddcfb70c30d419520b2d0f5c87a150dc20b03757061b863c7e08f532d6826842f427cc4f570c5d5416eae0e16870a4b84157ec821717064b87b9c2e2e1ac9582ce42e723d0105579ea0c105ddce18400827d5e30208ed11f0858742d2a0c55042d8316c14b60bd53e628342c2e16088b06f28352c2d96171b0f0d8232c196a0c41334074386e6064381126f7838610021fff0636895843c3a1e15042d8296c61fa0d0b04458242c11961edb069d85a042dfa1e5305e085c3419e1fb618fff87a14190a0a8578e0b518538c2d36105c7b750418fdd361f6b0827dc17fe08370fef837dc2efe0b7542a0858b4be95ed618fffb398413fe15ff0f6b87ddc11ee1e4f04cf85b7c3dbe0a7f047f82dbc2fde85410b16bea05a2c2175578b0c23d51d027916e8b0c7ffc6daa0d3f0656af904e0420de705f3829ec1af60d070f53a1a039cc30c01048e8334ce77e08690634859a42e1e178f052785d3c3c1e0a0f0f5c8340c15320d070583829ec3cf6094706f38311df8c20ab305929a8c3f8c31ec528106f186e77e085eee30dcefc13ed9c618fffaa703d8c308d30f118248c2e3a0a9d15046d186e77e1fdeea30c7ffc1352164f39df87d3b88c308010fff82a0413520da905d485ea43c2e0d170f1b87c3c109e164f06a7878041a02089d0f4eb8a8418da1e1d042d8316c14b61e5b068585c2c11161e8b0b6585eac12d60beb0b8d8326c2c761f3b04d585dac3c36099b05ed87b6c2dd636710f42a128413e208d37ad082b4c15460a533ba08344c16120825045882013eb4308d30fff878cc2d22aea10fd0aea842dfa323105d282a94ee061e530b298583c1b4616e306b98303d19426a995b4085c34124a09190683833c414f617311bcd6ba8613e208d30fff85bc415e26fa1284885f442caa16fd0584993642ca5baa1846987ffc3f4216550b7e8594c2ee60d7305b98299413220974f150ca70d790266d7062d8222c2e16094b06f587b6c3c360c0d58506328613e2e4a105848331415c22c4cf250c7ffc19c217451f766128612720ab9045c82fdc3fee0ae1062c87e44154a161116bb6c2863d0a1eb9605085d54b6b2699ce050c234c3ffe16fd0f298594c13c61e330b5187acc74ba46230b786dc872042a721048b858dd3301a7218fffaec843dae1f774cc06ec87d64208610b0ba6603d643ec21459082f5d33018b21d9908285d3301b321c9908335d33019321d1908215d3301a321c19082d5d33018321de908365d3301bd21ce908295d33019d218400827c5aa42998106308298568421e56ea90e3c046c461e856b1093564d88629c35e4099b5c18b6088b0b858252c1bd60a9b0fcd8786c1376a9810bfa8234c11da48b1042e9112d150209e30f19879b4168a0bb325919c63bac43080104f88318414c216610b00bc88411a608ed0b0e8216c1a16171b0f9d9712be4430c6d44108787410b60c5b068585c2c2e361e1b045a85855c842085cf610c200413e20b510ba8a4303e8435d233ac16d0863d720b034d80b1083c8430cbd0b5e859d388430c0d641087e442e720b39058b87c5c8d06592ae410c27d5a04188218636b82058102) (ReplayFast.packedGroup 4 0xb036aa869f463d72f9d0e3e8c785c146e08a976a86ef4613e21fff06a8830242c2e1637065b826dc14ee0d770fbb82bddcda21eb90596b9b442f261ff30fbabf243dba308d3736885e4c3fe6f9d104ce8367411060c830541828cc2d3ebbe0fce8e67442c3e095f40e866747cda2a1d10b3f832a4165a1e85736885e4c3fe61f756728687479da2179f40e8c32a55aa1fed185568363c3e3e0d5f043f825fd9da30ca9736882cb56da3e6d10bc987fcd3aa1e6d18fff822a538c2f1c16a30ad545ca821fff4568ad3453ca208f6c568c7ffc2c6e170f044782e3c189e0a4f0f2782d3c2e9e08cf3ddd8340c3d72b3015a80832b5e2c20a8eda68c7ffd7aa2a35104ff857fc3eee099f0b6f87b7c18fe1f7f0eff85a443ffe8b515f2083594e0420de705f3829ec1af60d0704bd87a9cef7ecb516f80a820451be09990f4c93f4528020b6f06ba968047fea1eaf051782a142fde68170fe28251479bdcb518696a4d4316a31fff0616832b41a7e93518fd082bd4a121a351b9dfbb945b8c2dd4166a86f5463ffe8081047f675463eea9c90f6a8c7ae55aa30cf55d8873546107e1f750f5ca3c436aa309175780755463eeaf650caa8c265c156e090f05878287c153e0b9f4e3085e4c186adfe1067ab7944123ec4913c8d8f40520220d2f059c88b246f3a701f0fb57794611ea9020cf28dcefc1bedee51848e85d757e01ce518f5c82c0d4ca1f651e648a99441352088f05c7a72434ca3ba510bb287c3c16be))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9ff063f87dfda461d5318469bfb456262099d0f81828cc11ae0ad704bb82ddc189e169f067fa08c41952bde0d898e78c42c4617d70b7b82d3c2f3e0aff491882cfdbc6308a97118678c613e208d3691885ab43d5a0d570bab831dc2cee0b8f044f87efc3cfe9231051fb9b443fe608a9060e8216c1a16090b057a93efba4630ca95b68648c70462d830f118f9b443fe60c356f28608c62eca1f0f050f82d7c19be0bdf67686b0c7b06208b7060f8327c1b3e0ca9736882cb43d7216910606b9b443fe69550ec18e20c4173a08d704bb87ae5dba18831c8188355c18ee098f53e8640c700621f9d06eb833dd4fa180318400b1f455fa2a7d10640822a577a1afd1f36885e4c3fe63e9d045487a143d72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf310540826a43c2e0d170f1b8243c1a1e098f06c787e3c109e164f04a78353d24620c8f736885e4c3fe682310f5c832a411eafc90d798c7ffd16621f97062b87adc1b6e088f060f8587c1abe08df0b6f8277c1bbe9231062f82bd41952ce10c598c7ffd5a62098505cb82adc161e1f1f064f82a7c3d3e0b9f6f18a08c55862091ed698c7ffdaa62) (ReplayFast.packedGroup 0 0xe6d10596820043ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b12 : f 12 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = false) (b84 : f 84 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 40, 65, 77, 79, 97, 99, 136, 169, 184, 193, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 136 ||| 2 ^ 169 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h40, h65, h77, h79, h97, h99, h136, h169, h184, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R3.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b38 b39 b48 b49 b68 b84 b92 b96 b103 b106


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1eb06eb4175a03ac1dad06d6c0b58335a09ad00d60f56e0eac06ad0d5682ab00ab61cac0cad0256862b06ff7822b002b43e5a0f2c072d0d96c1658065a1d2d06960296e192c092d0096878b038b6062c1a2d0516808b070b7c1858085a082d00160fe683f3607cc1bcd05e680f30773706e602e6867341398039b0f66076681b343598159bc17f8059a1ccd066602668633603fc08cd006687d303d3703a60da682d3406983a9b06a602a6865341298029bf0f260efe839340c981bfa05fd869302934049a19fc1c4dc1898089a184d04260026c3f181f1a078d0dc605c6f01c60ec68363413f80b1a198d8263006343d1a01fc0e8dc0d18351a1efd01460e46c1918091a088d0046077ef87c303c340e1a1b0c0b0d0e86c1a180a1a190d04860086e1e0c0e0d0306868302836020c1c0d0606810302037800307fd41fea07f41bf582fd00fd43bea0df405f5c33e813ea01f50f7a077ac0de835ea02f50e7a067afe04f418f5007a81bf06bf415fb017e0e7e833f409f831fb823f003f43efa0f7c077d86df02df406fa1d7c0d7de057c197d0fba83dd01dd436eb05ba01ba875d41ae80aeb865d025d402ea1e740e75819d069d414ea02741c75f063a04be811d430e810ea007587ed03ed40f6a1bb40bb5c07683b6a017d0f3e06dac1cf80cfa05b50cda04daf0d3e053e806d43d681d6b035a0d5a82ad40568396b832d012d4316a08b400b587cd03cd40e6a1b340b35f80cd074d404fa0d3405350c9ac1268026a1e35031a0d1ae0a3402350e1a830d010d618341c7d041a800d07f57831f011f41faa07d41bd505eac3ba830fa0dd5043e02eae007c19d504ea807507b560ed406d50fde83ef06b57c15a805aa1cd503de066a813561bbc18d5046a803507d5703aa0daa82d5406a83aab06aa02aa8655412a83cabc1ca80caa1a55052a012ac38a818aa0bbd022a0c2ae005403bd0ede87e503e5607941b9505ca836f00e57f816f066f43b2a0d94059504dec1328032a1e950d4a054ae02941c9500de832501256189408950f5e802503c5781c506c54162a03141d15075ec0d781a2a05150c8a048ae1abc0abd008a87850385602bc06150e5e832f012f7c3178342a08bd050a010a870560c1400bd020a87cf02057000a0ff283f940fc837cb05f201f2877941bc80bcbc33c803ca1ee507720d7282b9602e41ce5067281390639700720fb283cf41ec836cb05b201b2875940ac832cbf0f3207328199434c814ca026587190319430ca08640065c3f481f4a07a5039e0d9ec1678374a0ba501d20ed2f06d202d2826940348067a0ea581a906a94154a02a41ca5c1948094a18a500520792c3648064a1d2506920292f8649004941c4a06241a250512c0448384a1d3d06120212e082400250fe283f101f161bc40d3d05e28771037178171027143d8a0ec406c586b100b14398a0cc4053dc0988318a08c50c9e01a2c3a881a8a194504a200a2fe1e44093d009e819106914048b0e220622861141088008b87e103e140f0a1b840b8580e1076141b0a05841985e098401850f4283a101a14350b05420142872143c781c7b812106214110a0084063d87c103c140e0a1b040b05f01820e82868f41a080a0a1905824100414147a023c1c3dc1878087a1e0507020c1ec0c08340a0a050e020602f04020ffc83fe4107833f304fc00fc87be41df00df386be02be405f21cf80cf9813e000f43fba18f808f9f803e03f740ef21b780b7901bcc3af01af205790cbc04bce01781e79073c869e009e607dc1c79063c811e061e7821e001e437ba1fb80fb903dcc3770177203b90edc06dce05b819b904dc87ae03ae60bdc1ab9055c80ae072e7c1970097218b9045c01ee802e61f380f390eee81ce06ce7059c019c874e41a700a7306ee0c9c824e40bb80273c33b83c720e39031c0d1cc147004721c39061c021ce183800390fec83f601f661bd80bd901ec877603767fc13b80bb219d904ec00ec807761ed80ed9036c86b602b67016c0e6c8336409b031b3046c006c87d641eb00eb3c36b016b203590eac06ac815661958095900ac8796039670f6e032c8696414b004b30e2c062c8116430b010b3e00581f9907cc81e606e64173301cc0ecc836640b3033338266006643d320e98069986a600a6439320c981899e089800990f8c83c601c643633058c076e874640db81a3386b702b7405ba1cdc19198046078641c3206180a19f808607064183204180819000cc3fd01fd207e90df405f4e03e81de906f4817a067a609e80cdd026e807a07ba783ba0637411ba06e81ae90574c05d039d20ce902740474e00e800dd0fb483da01da61b680b6901b4875a07d77c1ad00ad2196904b400b4879a60e68066907ae81d706d770d3405ae80d7414d03abb01340e348357430d00abbc32b812ba015d0fd407d4c3750175203a90ed406d4e1e5c0e5d02d48197066a609a801a90f5483aa01aa7f0d2e0654812a4315014ba08a9802a07ca41e52025c1b29c38b8065205290c940494c1c500c521a290514062ef01140e14830a4085000521fc983f201f2437920bc803c9c3b901b9205c90ce404e4c03903d920ec903640d64f80b207324199218c8045d0c2ec10b800ba1f9d04640064e1f480f4903a483e702d2603481d4903ce8352065278252005243c920e48064986920292404921c480c49c0890373a0b9d0c2401cec3b38109200490fc407c4fc0f1037120b8901c406c4816261988098900c487a203a27034406ce86a240b38151301440e448322409103113c3e101e1207090d84058480c261d0805090c848242004270f04070481824341014130cce0104870241338033be0c0804090404800207fc43d3b07f803f883a7437e017e380fc077c41be205f009f1807c07bc41de206f01af1e0af002f10e78833c013c618f008f1034e803c07dc707b803b886dc416e03ae306b802b8865c412e002e3fc3ce01ce206710d380538809c604701871003886a701ec70dd805d880ec43b60153b014e0e4e866c419380363c3d601d62049d05580158872c604b018b10458802c03cc703980d9882cc40660313b0c980498804c43c601c63e06300a310118870c030c4113b02180c18820c400603fa383f401f4437a20bd0009d8374017443e3a09d00f1de071c1b1d076881b402c7435a3018e01688734419a031a387470234401a21f500f5181d406d4416a203501d51f8347035440aa2051c191d048ec12a002a21e5107280328e1a500a510e28831401146185008510fc883e401e4786e402e4407221d900d91008ec3c3803221e9103480d48e0a9002910e4883240124618900891070e802401877c3e20343a0f110d88058882876021c03110e8887070144700880f08838440c2034230e080608810440020183bc07c03bc2041d02f00cf0c13c0103a01e10f700770e06e0001d0d7082b807fb61ce00ce10270863802387f00700fb083d840ec036c205618658025841fda07ec0161c37d817da03ed0ef606f6c0f40374205ed05d00cf6f04f600f687bb41dd80dda1da186bb02bb41d4206a01aa1c05d805421ced06760276c31d811da00ed0fb607b6f81db032840e421b2003210e90c1a400a42192104900090e1e200e21031086880288602201c21061087f006db783f001f0416da1bc0036d877006704138201c01ec1c1d800d821ac10eb606b6c0ad832da0ac10e600660fc3180118200c10fa007a081d061b40096d00b682d000d070ea006a081504328012830f3607208290438801883c0880308200410fc007c081e061b800b8101c08360016070cc004c0806043d001d0307360340819b435001503e02801a6d0e40832001204310304400040829b43e001e0381c006c0404da1c6c0b0180c00740418da046c0d01e0500186d0436801b06406090001010f008380018070d000fd68280404001f5b0e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b0f2d82d6c2fb6093b06ad8e1226d3329a91b8c8590c6a321e5f0bc687f7c613209271b748e26610b6163b10244c2663eda1693054982a8c47213719860082f1c3f8e085b0f2d87e6c2c76083b1c244d4661802099304368220c69d208291024858ec12760d3b042d8796c16b617db050387a1c3f0e0bc704938596c3d4e0b430ba08cdc43fbe0c4d052f85cc42d6a1e65047883654161a25e98b7a827d4146608ac98f4c216c3cb617db0b2d8b3a26dd30c01049387c9c10b60b5b0fcd828ec59d330490ba04d3a618021ef10fb68264c62923bc90bed87f6c10760c3b051d8216c14b61e5b04ad82d6c3f36163b04e38261c17f609070f9385d0466e217310fef8313414be1e6505e4836542fca1e9d15d485b4c2f06206984d1877d43e5a09330f448591412492ba985c1878bc2d2234c10b1a87aac2ee60bf30f304a6a613260bfd132487f7c2f1a0c4d0f2f8297c6f12392904218eca4409231491de485b4c2fb60c3b04c18216c12b6080704838a1027653163b0f1d8216c14b60a07060382e542fca28409c94c300410da21c91de4820a44092163b049d8216c3cb60a070f4387e1c178e165b06a185d042d6a17310f32822b411e20d95058685bd277930c010f78833c415e21fb1069885cc44b931e890ba08a72612761e5b0b2d4872618021ef10fb6821b42fb61fdb041d830ec10b60a5b0f2d8256c3f36175b04c38211c3f8e09070ba08350c2e621e650b5a836542fca1e9d04ae82d743bea0d210624822b2629308a71b188216c3f6236498bed833c24c930c011a448249c3e4e085b05ad87e6c2c760a3b1c24c5d04409230498b9882bc240931ef10be4820a43d1137898f6982c0c67120ace95c4c78c43d1133898b7887a4c17921ed90bf087d543e5608ab0bb9823cc1616089b040585dac10a616510fd987ab415222c899030835b269130c010fb68264c2d260a931e08830cc12ba16d30f4e8229c154e0b3d0f718216c3cb61e5f05038596c171a1741052f8f8263cca0d949704c30043de2099306c088dc4139217c90414878943d12163b0f1d824ec1a76085b052d8796c16b617db050382f1c124e08db0b6d85e1c148e09470f538fdc463221f6d0436831cc2f1a0c4d13908797c14be1fe50478836542cca08f50f4e832342d1a1de30fd64fdc62c860b4319b887f7c18e627211b284cdc642a2099291b8c2f2447613d7185e387f1c10b61e5b045382c9c62e3169305498f9c611462bb09738c264c2c8e0947042d8796c178e092705538590c2d260a9304518b94250e3099305e387f1c10b61e5b0b238229c164e219095d8c2b8c2da533b18f7187a7247630c0104c98d38443a20ab10ed0821c418e20bb10bd0823bc3cbe178d065687f7c1ae63fd1061a828d4110616910f178b0c42c8636311a9885b4c3c8a08d904bd835ec10b60a5b04938791c78213531845182c0c2d260927042d821ec12f61e190bac4d8c63de208a70f538216c16b617db069d8a18258631ef105e387f1c10b61e5b0b1d820ec50c13fd18f4987aac135615ab0bb9823cc15e60b6b064d859ac1a1a0d630429821cc125a0d6c90e8c264c19e217db0fed820ec18760a3b042d8296c3cb6095b05ad87d6c15b6163b05c38591c114e15a7066d82cec2d8e0bfb044387f1c120e1f2717008f6442c8636510fef88546152627911728c5acc2da536518f7887db42f1a0c4d0f2f8297c136a1fe506ca859943d3a0d3d0f1e8360c18c21e8d056485e424f231f6d0b4982a4c3e4623918f1e87a727b23099304218da44136a0a5f06268c6463fbe21918b498f0445d230c330b694da463de21f6d04c9821b458221e891a8885b4c1a061e3306198580c2b6a09250b4987a74199216c90fef8205418c2178d0b9e87a343cbd35118fb68251478221fdf0bc6831343cbe0a5f0ff2876b41b2a0bb30b328778c3d393c11900887db258231f6d04c989b842da627e10fef880462d260a9304ae8df8619c61e9c93f0c7db41326178d06268797c14be1fe50b5a836542cca1e9d0f818778c3e0a1e8d0ed9824924dc3099306428340c2c660b030488834c4149134e195d08b80462c20cf10bed820ec10b61e5b0b2387f1c5d020b4306a182b3c17fa088313c0878bc2fc216911ca04c58618021ef1063882ec43f421e5f05c68297c172a0a0704838216c12b6163b061d8a1863d120d310578481861a5a08089fd0c7a4c18d6089b06068ee86155a085295d0c229c194e0aa70b5387a9c10b60a5b0f2d8256c16b617db0add82f1c3e760d7b05238251c14f60d3b1a508e284168534a194108350c714317b30b39835cc104a1fdf0f9a8c4844e430ab10438831c411de1e5f0f31832b42f1a1e0d05b68a48648420c6a9890c30043de20cf10bb8834c43d122c210f6482e8410312221847987eac16e92c21843682534175924218bb982daa704309030f4e4a0863de208830fc189d042ee21f3515e08ef061a621e8895e0c592453821e2f16c0826442c8a1e19047483562538316f10b6c85a442c6a1eab04d585dcc11e61ff30b858594479830be104044b30611e608aa9a60c5a442db21e510b1a8b9043fe520c18bb987fca7e8309510455823cc10152741860085e8410312b41842d85f6a66831f6d04c98780c1a0622809aa0c2d0c4f020d429ca0c7d542c6a2e410f95485062f621e889f20c2dac5c8317730f554d9062e820af10f1085e5254830c0104108288415e217951a20c30ec4883095b04834e10614760cf09420c7db43d3a0d5d0bca82654169a0c1493c0c7db413260d8305c187a742c0616d296c0c7db416860d4304818a6061b061e9c98c0c7db42cfa17bd0f4e4ba063eda099305a18350c12060b031140c7a74130616d29640c30043eda17a90fd48e00251030b5b05a34c206180208a705538216c3cb615bb0b2d83064103217a9057485d025a0308010b788587c113e290184c08202419e60af30f854b8061326167304b985b4a74030c010fb683064103217a90fd4823a419d238018f4e8a0062e820b471000c2d6c1ab5) (ReplayFast.packedGroup 6 0xa690ba04f9363d261fb304398214a4c9b1ef10add85eec10b6095b0b1d830ec40921e890fd8833c2509b0c010fb687ea42f522f8d8f4e87ba42e81278d8ff98282c2ee616f3044d823ac6e1a176c9ac6c3004630a0c190574821a42e81218d8f788264c10da15f90efc8782416121629049248a363e9a2c0c9e46c7ffc16561feb064a82254173a1ebc9846c5df43e7d208d8fbe87c3a7e1b176d04d6884326e1b16f10f49826b43d5a330d840482cb410a53d0d853e82ef43d39350d900085d024a1b0c911c86c77841011290d84d682022621b09491086c7ab440e93e0d869582cac2ee60af305858302c3ed6220d8bb68903416d92c0d86ad8a2046019240d8b788794477ea09509806c7e6c2cb6085b0f2d8249c154e2e589dfac25242f12080899facbe9473ea3df584a38e7146beb1e5b049d8812273eb3a55151a82f243f22397515ba85bc43de229350bed820ec10b61e5b045387f1c496a09ad065687ab43cbe1fb10f44826241012387505854add61802163b18f4824ea7aeb17310ba04b5d610b6163a9abac5ab4155a20749cbac33c42fb6083b042d8796c15b6163b0b9d8229c3f8e24b504d6832b43d5a1e5f11da8e1d62ee60b6b0bb6881d62de21e930696824b44f6b080904298322c13e61e9a91dac5bc43de21e9304c987ffc16161eab060d8226c1012085304c487b4c3d1216d31c6c82c44172216350bcc87a0a496b09930fff82db416d617730f558306c186a0a35044185a443c5e1e830eec82ccc2c8616d305fe8de22526b0cf11de482ac43cbe0cad05b68a48414193a35865682832546b33550fef82f242de21f6d0fec8b61410b6163b15c2820ec18761e5b04ad87f1c2f763185060c825a411d20ae90f74878bc11de1e9d0b6c833e43d0a0b5d063487ea42c861daf05678220c100a0bc50fe5858ac2ee609f305858232c19d61e590bb682db41292206095aac24b410a5335598aa833c4570a0bb10b1d8d8c410b60927172c4c5562fb60a3b042d82d6c114e1f27172c4e956180209c90414828944092163b049d834ec10b61e5b05ad85f6c2b760a070f4387e1c178e09270b2d82a1c3d4e2e590fef8f7942e822a95052f8865618021f6d18c2821843dd23d5906ca4aa56180216f10fb68c614183209690bd0823a415d21ee90554823c43c5e08ef0f4e82f443e6216d90f42833e43f520b5d0ed782b3c2c860805044182f143f96082b0615858ac2ee608f30579827cc121608cb05e58572c16560ceb0f2c832e43e2a0b6d04a487f0c18263fa111f2c76c414f13de58b7887db42e6208f105588d19414be3185060c825a4155217a90434829a4159e1daf0f4e87b64100a0af90674834f42dd21e2f0b21823bc3d0a0bfd05e287f2c10560c2b0b1585dcc11e60af304f982f2c2c160b4b0ae582cac19d60a79064c87c542eda17890609830c4197134658b5a879941b2a2065058685ed240cb09930436897a25f4b2da50512881242c76093b042d8796c128e28c496d2c30043de21e9305e48e7144a8a2a25042d85f6c124e0cf105788ef2415620d310b9887cc43cbe17410ed78596c3cb6093b055387a245cb217b10fef823bc15f21e630f06831ac14d61773047982dac1a360c9b0bb682db41a260aad0ae98214a544b0c010fcd85d042e620af1041d830ec3cb6095b0fe385eec7f8b1f6d0fec8c61418320d4305348ee12678b15d311e2c7ccc10a53dc58fb682e542f2a08151eac4e71618021ef10b238251c168e085b0f2d82d6c2fb6093b06ad833c415e20d310b9887a24176217409462c7db42b760bc710224fd161802164705a38216c16b617db0add8356c15e20c191aa2c58842e8125459b228591c128e085b0f2d824ec40922d849b22c7db4430a1fd916c28216c2c762b85041d830ec3cb6095b0fe385eec408b0b4306a18c61418320b5d1dc2c34f43d392b858f78833c415e20bb11de04b616180217db0add833c42f4231858fec82062430b1f6d0512881242c76085b0add82f1c1832081915dc82d0a590b1f9905e24d2163d261fff05e4828b46d7232b90bb685dac11e61fab040d835d4660b09d3050148c1610b61e5b0bed8281c12760b95102487e8419e1210585ca85e541a860b43049e835743d392a05860082f1c3f8e085b0f2d87e6c2c76083b0f038ebe2600b0c010b238251c168e085b0f2d82d6c2fb60a07049d8356c75f12df986008229c154e1ea7042d8796c16b617db05038596c1a763af98bca85d0440923b78917cc32b45cf23e4105b64d3e6180209270b9387c9c10b6095b05ad87e6c120e0a3b1b204ede63c420af095bcc300410761e071ebcc33c43f420b949abcc2f1c3f8e085b0f2d8591c114e0b2719b84b9e6195a0c349b3cc5bc43d260d2b059585dcc15e60b0b044d87dac6f72176d05b6878b42c5a3fb984048bee62b5a08529bdcc5bc42b921dc904044aee616ba1ee90f4e48ee63d5a08529edcc7ec43d112db9860087bc4178e1fc7042d8796c3f36163b041d8cf626d730a2d0bf085db459721754995cc28b42eda0b55165ccb3042ed534b98bb98226a497309930b59826cc151930b98fd5823cc2ed53f398479820aa5e730c010f7882cc4126225c8959cc7db46eb20992919cc30043de208a7055387a9c10b61e5b05ad85f6c2cb60d3b19ec4d8e618021ef1049387c9c10b60b5b0fcd858ec147633d8921cc30043de2164704a382d1c10b61e5b05ad85f6c12760d5b19ecc33c415e217410fd88ae226bb3098d1f6c4976610b608a69cecc31c43fca0cf11a2082e527db3385905e4833643bb217d90f1782b3c2d2217e116ac8594269b30b5b06388e10271b309450ed687b2261b31f6d0b4982a4c154633b09bacc5a4c15260ae30f718cd662da61f230f4e4f5662cca1e9c96acc7fcc10161773047987aac11560a35063685d525cb31f6d04c985a4c152608a30551889666fc216d29e2cc264c114616330efa491667ae209929c2ccb82447320d730f128b8043fbe08a70bc68216c3cbe17db1de448e66180236990b238251c168e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e93118982e141a8a1e850bc28d7b4101217630429835b418062293066a823543baa17d51f498db8c149a08f304b54fa4e10020d1504d285694143a098106b4828f245270801065582aac2d560af30b79827cc10961e8b0ecd87d2c3f120833064c829741a723de29189c20042de21e931471820241a5a160506b687ab410a60c031b71823cc1056096b05e2829345bc60cab055585aac15e616f304f98212c3d161d9b0fa587e2410660c99052e824e47bc715c10ed44b78e10020cd5046a826942b4a17d5050e826041ad21e589b71c582c2d160b4b04558566c3f120c99066a820cc2f820d390b184a38e3d2609ad1581835b4125a08530b4182acc3cb2093511b1c5ee44cc53d639b418e10c5dfa3263122185dcc71461651060582bcc1ad60a4c9331c30f43ec53a638add8356c6b193263840085bc43d263dc310518578417c238a30bb982fcc3fe6099b0f288798411421f211a51820242e161f0b04458322c11e60af30b79827cc199616eb04a587a6c14320c59052c835142f0a35ed1bf64d28e135a0b851d1e4e28e16e60b0b06c58f90a414708010b7887a4c2ca21ff304058302c2ee608f3057982dcc16160a4b046582bac1136168b04558566c2e360a1915a182e141a8a0b450bc28d7b410121f8904298db34143a0a83052c835a4107a15dd04c08244c3b8209d3066a4f70e100216f10f4985f842ca21ff3040585dcc11e60b0b06c58232c12561eab044d85e6c2d161f8b05a5822ac2b3636ad06b6824b41a5a35ed0429820242d0639ac95a1c7a4c660616590bee85a0c143a08530bfe824b41ada17d5046a4f90e100216f10bf08578417c209810404826b4170a0b490b508cc0a48871e6b05264e10e10021f451f268226c19360a9b0b4d85dcc11e60af30b7987fcc19960cf304a5879442ca217e10af082864130208a1062c4da0e100216f105b5823ac2ee616f305b982c2c1b160a0b0f28859442bc20be104c0820243e4209ad05c282d22560709ad05a44cc0e149608cb166e4f40e1802086d0b238791c1a8e0b47042d8296c12b60b5b0bed822ec2bf60a070f4387e1c178e08db0bc38291c2b8e168706ad886343f5a20fd0bc18350c4c3a17410ff2831c41b2a0c8d047a823c24bfb1e2518a48b80253fb0a071c4c8f1b243fb0b030442876625dfb3f0d05b64dbf61326164704a38b9c410b61e5b049382a9c1526169305718ba4251fb1e5b0fe34c3f642fa1e92907ec30043eda17e506ca879942e820c71064687a3411ea173d0478831842fb61791042d82b6a42fb247d15aa8e9f25cfb099306298580c7d393a7d923e8f9341ada0b6b0bb987aac15d62fbc923ec326c153608f30579826ac2dd62fbd91d6824d26f7b08010b78832443e22098105b9833cc2ee60af30ff987c2c7982095098dec216c14b61f9b04c385d044d7b1e650b9885bd2557b0c0105e387f1c10b61e5b0fcd8781c7c121740945ec7db4152627dd0b494fcf670421642979ec300415e20cf10f188acf610e21740999ecc2641a85233d8436859941546169304938349c10b60a5b06438261c108e17b5045682bd2747b26dd05a44a8f6182e178d05cb488f62cca0c1506ca4b0f63eda08a706538216c14b6092705ed82a4c2d26097113eec2a8c13c61e9c95eec3004124e1f27042d82d6c3f36163b051d881247f5931dd860087bc413a215d104784db7613620b48936ec2e2c2f1608f30b798592c15962cdd850c8316269bb09930b2182c0c2da60ce305d948376178e1fc7042d8796c114e0b27172c4ad763eee335d8bc6877da46bb0c010fb68f7142f2a0b950b32879943d3a093d06a182f1c3f8e085b0f2d87e6c114e0b270ba08b964146e178d05db4e1762c760d3b042d82d6c124e1ea7159c4de763eda179505ca87f942fca2a050f4e835741685359d8f538b9624b3b1f6d0bca82e542cca35cc90cec83042ca13e9d8bc18590a5d3b163b15ba89a7610b60c711b244aa7618021f6d102485f241052163b0f1d824ec10b60a5b0f2d85f6c3d0e1f87046d85b6c2f0e165b054385e444c3a1741063887f9418c208f106ca823d42cca361d9d1685a324c3b17311a32823c2543b2dad186c881245aea0926960ec256c2e4d341d9c0e825da483b15af1c0ec7a8c3e6216930f5c8349c14b60cfa9bf6c2a0c10a636cd050e4afb62de21e930b02878144f692ded8ad1834ca6bdb0b850bc2881d273db160505e24a7b62c32089898f6c7a4c15fa16fd04fe8773c2fc216510ff98202c2ee608f3046582d2c2cb20d45044c4a3b63d260c6d0f568214c3c0a0c031b668219419a92b6d9de48ad043f35236d8f938d3646c712d6d8f3a820ca6adb0a0704838216c12b608a70b938ace27cdb16050ef0822626cdb1e930b7e87bf43c692a6d8b5a8a53264db0a0b0b79823aa78db0c0105038241c10b6095b0fcd858ec18763fad95c28b3a25f5b0a0704838216c12b608a70b938b962475b0a83050e4f6b62cea086496d6cc03462aa272d06004e6b63cb20935055982d242d42083d05f24dab62de21e930636826b43d5a08090429824143f120c031b668326419aa08330be0834e43b51372d922085c9a4e5b335516744ecb640922b2d95c28ef22665b1f6d1ce68f3327a5b08a70fe38ba026a5b09ad1030494b63ffe1feb0b8d826f43c25212d84c38211c40c92e2d860c8d8b63f521e9c9316c7d743d393a2d8b9e87a72545b1dbb052d879ea445b31851e16ca13418312c2d8bf087b6412a1242d8fb68264c432a0d950add8599410b61e9d04638229c3dd216d304c18f7363bc608bc96e6c33e411c535cd8bf287a724b9b0be104a84e7363c0e0d070f2d82d6c3f8e1fbb10224db362ffa0bc304194eb36469a1fc69566c2414106532cd84008229417693ccd8b2685e541802164d13a64e336140e1e071866c216c3cb608a70fe38f5326e9b179513a6cf714769b1e650ba04ad363cb61e0699a6c256c1875234d8f2d82eea7a9b0b4319a08350a6a9b0c3b05784953618520a110fa84a53618ca179498a6c7a74429b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f317434b49e2e06164305e387f1c10b61e5b0fcd8591c1776222c9b13c30046e8e085b0fcd87d6c15b6097b06438591c2e8230471ee38c09e2f8e1fc7052d8796c2d760bbb0593830642d2623c78551879a27b8f1f6d0b218350c3c060ad50b6a87a742f221ee918c2876ec177617bb052d8796c12b6098705fd85c9c124a0a93186c82cf42f6a0c6106b885bd26e8f1f6d055d856ec178e0c190b218f51e16ba1e6896a3c34d4156a344692a3c7f941b293947843682d0c19ba16650ada4f91e154609030b498f1cc2c853a47856382f1c124e16430b4982a8c3e053447868f8350c54da2b4d0fe34c11e18021f5905d082d625f0f0adb04bd836443eb13b8790ce8cc0a570f1f6d055182d943c060b5d048185a4c1a4e0a5b0bad8336c1a220d209743c2f1c3f8e085b0f2d8776c2c8e083b05938b21e61b2097104784921e18023b07145e8249c3e4e085b05ad87e6c147625069d83c30042c8e0b47042d82d6c2fb60d5b1283c33c415e208711eba4c41e50b62e0704cb8a1ca5c0f1f6d04c988fec2bfa1dfd0f8b8347412a62bdd05498a01c3fb216429403c2f1c3f8e085b0f2d858ec2c4e083b1d968edcc3fc533fb861c85ce247f70c010f788264c7ee61f6104708338415c20b810fc0858241a12283b189d8beb462aa20dd067882bc43e62353b172c8249c1a4e0b270b938216c14b61e5b04ad8776c3d760b870b5d879ec2e0e098704ed82fec110e17bb04b88faec18a608a3123d889ea54f70981193dc5dcc16e5227b84c987f642c861e331a75491ee3eda0993043687f641832318506a8887f41a7a1de90f3489e0412b208dd05a182494126615d5057a856d4161a0d949f5dc264c2da60ae3155d8892c63092abb8fb68264c10da1fd9060c8c6141aa2164306a182d743d3a1e690f9e85c0c2d3209250ed9822342b6a08f506ca4b4ee3c8a1f589a9dc229c587a085b04938c362627709930b238791c128e085b052d8796c2fb6092705ed82a9c19e2169305498f9c412e1283b84c98896c47b61647042d8249c4fb7169305498228c2dc616d291edcc554517a0cf105788249c1a4e0b270b93829c43e62085b052d8796c12b6177b0b7d8321c2d761e7b04fd8261c17f617bb051c85ed43fb21f6d04c98c56c2da608a310fe83064630a1e69046e879e415ea093304924c56e13260c53052285b8c124a0b79054287db42dd22e2c912dc229c154e085b0f2d8249c128e28bc942dc30043de21f6d04e4828a43f8a0c25051285f241052250b04b087d8411c20ce105d38299c2dce1de70f0b85c5c3e2e1e9704cb82e043f023b8b17d68c55441ba3eeb04938349c2e4e085b052d8256c3d76097b0bbd85bec190e08a70b5d8261c134e17bb060c8c614783616e90f4e82a8c11ba0c69051c8d22c2ef216e31d154f06e3eda0ce70b1c8e07447d6224b0b218350c3eb20b5d069a82d9c3cd216d90b818972a47d709931a7585b4c2c860b430451834d41a66172d1cb54fbae3eda169305498b964154608a70f4e8216c2e7a2ceb8add8c61269d7099304938349c2e4e085b052d8256c2ef608a70b5d879ec2f7616390b6983064703a21fd0b01879a272d71f6d0f498264c10da309904938349c164e1727042d8296c3cb6095b0bbd8201c170e0c47045385aec3cf609a7044385eec2c7216d3060c8c614703a1ed310fe8228c15520969069e87d9c3cd209670402823e4133a1603046e87b642fc23f0b05a1834cc2b6a1fad0b288365461160891054882fd47c5608f11b1582f442f463dcb0bb98242c1796089b0ed88214c1b0a0a789f15c35c4161a212c9b15c23c43eea0a8c9d15c7db4132628bd049385c9c10b6095b04e38229c2f7616d318c287da42dd22e7d0f4e49f2e3b560aeb0eda828742dca3fa09ee5c272c14360923065c4972e3eda086d172c8249c1a4e0b270b938216c14b61e5b04ad87aec12f6177b06238569c2d7608870bdd858e4183231851c0e825a4449616430fac82d7416ce1de90f3487a141a3234dd1625828542f5a16911b4182fd466063843177e85dcc4885224b85c18260c3bd12c4b8436856d41a85244b84298e12e69720b6a9425c32e4139615cb0bb9823cc1136082b1a854ee2e3eda09930b238791c128e085b052d8796c2b76092704dd835ec154e31850b4982a4c2e7a08a30b6985b8c2d661f590ef44d22e14e20d710bda827d2511715b505a14c22e3eda223d0f4e4fc2e3d261ff3050585dcc2de6089b05158f93410a60d8505e24d42e7c9a0bc49285c7db41326287315ee881242c76093b069d8216c3cb60b5b05e38251c3d4e2e590afe877f42c85380b8fff857fc192e159f047f8af7457e63f731d798812257e70c0104c98789414e61e730b698229c154e1ea7042d8796c16b617db0b2d834ec7f593af3849d834ec3cb60b5b04a38d67259e716471fa28216c5b0938f3842d8796c2c8e0b27145e4fdce738a2dac97b9c7ffc2efa08fd069f4edce3de20cf10578821c42f620d3115ba87a224ae70c010fb685f6c1876085b04ad87e6c2f763185060c8a9ce15d216e918a6489ce3cb609469e39ca3f4164d2c738f788264c2bf20bf9120e4a1ce3eda09930b61857dc57ba16929bd9c7a8c2d2527b3840085bc43d260b7305858362c189608cb0f5582bac2bd6091b044d85e6c4da6176b0675823cc13e6168b05a5822ac2c36159b0b158af4c746608090b0287e24526608530f5685e142d060ab305e2824d43cb21fdd04d0876e42ed1293386018326419aa0833069c8597412ea0b229d19c20043d2609ad05c28ac0c4fa608530f028300c19320cd505e08597413021ea1187e49f4e2d063ed305594af4e2de21e930496834b46bda370d0429820242d060ab315818fb4e126a1e59040688d8a4da716f10f498bbf46ea634530656835b4125a0d2d1af68214c10121683055985fd4560537538b7887a4c145a0d6d04d687ab41012085315f68300c64a616f30555833542cea0a750fc4820cc131609f305cd4c94e3d161d9b16b687e2258a71e8505e24d14e2de2) (ReplayFast.packedGroup 6 0x80b06058282c11e60af30b798582c2b9608ab0acd85c6c11d638be9adfc56ec10b6097a9cdfc7db43ffe15ff05278277c11fe0d3f063e8eafe7bea1e9c955fc216c2b7532bf8f49826142d620bc505a4828145f7138bf8b7887a4c627e0913169f82024135a0d6d04968214c2e660c63061c8b17a5a7f1e930696830141ada36cd11dc4c4fe2f3a159d05ce8897c6c7f16f10404830c4135a08b9065c830e41a8a16b105a4490fe100216f10f4987ffc3e8608c3056187a5c136e179f04bf82bb42bda0d9304ff82cfc13ee09bf04b787f643efa315f04798582c2e1615cb1eaf85dcc1b16092b0f558306c3d06275f040482a44135a093505f28280458bd275f84c4830144c9a17390554830627abf1fff05f58346c5cbd255f840082b04198208b898afc7ffc2fd60b1b172fc26f41225365f8400826043cc20b730bb982fca44bf0d2d05f08335258bf08010b7882024186209ad0f9c824d41a8a1ea115814de7e2ee60b0a93cfc2604681e3f8e95cfc590c2c0621c891cfc300c3c0a089896cfc20043fe62e4f0bb985aa4421d319f8b488e10c4886177313d94da7e2d22226e934fc31dc13ee1797194fc5a447ac5229f8b488c7b2793f0c010f7887db42c3a26af0b3283654140e160704838341c10b60a5b04ad82d6c3d76177b05c38271c3cf60cfb15e7830ec2e4e1fbb14fe825843ec20ce105d38299c2dce1de70f0b85c5c3d2e1f8105e48f7bc47de1f310ed18dfbe15e208f10612829c467df16390f5c48fbe5bde1f669ef7c7ea42b312def84b385f843db2080518c28803c18320b97055482be465de0a710fb48d7da65df08010b788264c19ce224b0ef485b4c2f321ed31727825442ca20891054888adc13020cc117378f5be10120d2d0fc482a2c3d1617730b798292c2e96224e9737c2c2c111617730b798352c1296224e9137cda0c64c53c6f85038241c10b6095b0fcd858ec1876204916d74febe3f36165b042d8796c2fb6093b19d7c812419e123af9e278264a7b5f0b830b694b6be18021ef1067882bc43f620c710f44878c42e812eaf84938e26446d926af85e48d2bc2c8e085b0503859941b292caf8f0c83562695f1fa70b3283654140e160706838216c14b60b5b0fcd858ec170e09c70fa387eec3cee0c010fda8f93c579e17411ae7831cc13ee08f70bd385e5c1aee0af70bdb8a0bc3db208771ea787ea419b9282f9ea7833743f5208771267831dc2d2236831ee14af3e18021ef104e8877441412212c9ae7c30042e82356d05bf82d3c3b6e1fdf06cb85bfc17fe3d4f066e87ea4185e1ed91c6785e0c499f08e918c24e33e3de225f705c1859c43ce216af0f448207c2d2238430f42826247e1d3d4f860087db4132609a30fae85b4c2fd217a112fb4f93e14d20c189727c7fcc1016177304798292c1696224f8b0c82c62789f16b304d982232689f0a9b1f264913e183233711427cb0742f75304f8fe887e22409f166514c04fe3e100216f104a8879442bc20be105488a402471f1e930f5687f5410a61755046a8241410ba3dad0fc44fa3e10b616469747c5db46e1a0b6c9347c200416e6089b04c08f9342bc2176d193682542491f25d904934e23e17c21f889447c25443ca215e11bde4fc3e2de216911b418910c2ee60b0b06c58232c3d56091b044d85e6c51c608089487c5dcc11363e4c9087c2dcc13013e0f8ff98282c2ee616f3044d823ac7c9a2efc9107c7bc42e9208c904924d03e64f61ff29207c7db413260aa3045188a02401f09930b4982a4c613208a30b598251c2da61e5b05534f7de3db216d90fa74d7de2f0625f784c9826cc2d661e8c98fbc5a4c61321ea305518591c10b60abb0add879a4183122f78fc88a5dc59ef3f771a7bc249c2e4e085b04ad87e6c2c8e2f369fbbc7db413260a93184c85acc3c7a16470f238216c14b615bb0ae38e5de7402178294bbcc9dc2c8e085b055d856ec124e0c190b4987a8c478d32778fb6821b461320b270b938796c12b608870fe385eec120e0c1918c2886541a7a1e9d05ae8a22a476f1e930fa18230c15860caf0bf7825bc3f9e1e85047c8201410f217391d5bc2f2c2ee609ca995bc59842eed22b78b7887a4c19e60af30f8582a6c10120853060283614614d2f378bdd888b26e6f080106008ad9c196a23e705908360475ae085b0bed856ec140e09271d2383064630a1693068c8e80415520969057485e8410c21dc30b1787dbc11e208f90f4282f4419ea284b06ca830141a3e3ed704c08b4043ee60cf30648823cc15e60ccb0f258b3727daf15e10ad2859847d2e09509d6bc7db43f361f5b04bd85bec190e16470b138c11c2c5e3e171f23888b43d3a1dbb05dd85eec3f763b270f748296c3cb6095b05ad87dbc19b61e7b0ffd82fec187617270683823e43d0a1e11049285a4c152630d90f4c8770c167a171f0bda82aa4692e0bd106b8833d450960c6106ca8301416220d1f134b857842b4a16610b288fa5e3f82080b0479857ca4d2f080104c08b4043ee616ad1b6e823cc171534979096823c42eca0ab1050a85a44195a36831c21835b41a5a39170bb982fcc3fe61e510b28857843cc139178b7882c2c1b162b0304044f85e6c2e30270b214d85e3eda3817069385c9c14b6095b0b6385eec682f1f0305ae83062702f169305498a2f461b20aa30ff187c0c3dd216c718c28cf9e14b61dba91f3c30043eda28e7042d87e6c3bb616fb0b2385d042e6233270b218ae1c3d3a3b2712738256c2f761ec7111687c0a49cf0c3b0b938b21a51cf1f6d0add8249c748e0c1918c282a4c2e7a2c8095b3c30043eda2d4716938333c6c4e080506c087d042e620d6519938590c1a861e030b6a85ad41a3e2ba70f4e8591c1a8e085b04ad85f6c3d0e09270b43823c42dea0a930b8685ed2574f1f6d1cd38216c2b76092718c285cf4152539a7840085bec5f0e162f0b488ec9c3ede08f90f428c29c13020a610f288b29e14163f0b0b79821cc14560bc49853c2dcc19e61773057987f2c1536350a9d93c5ba413c60b789993c2f1c3f8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f57053b828bc18de17af0fec87df47bea29fd37809a644630a0c19053492a02bfa30801060087bc413261fff3c48828043e8215e12bb09db442f9a1fcd048b834dc1b1e1f5f043f829fc1afe0cf7065f82cbc2c7e1fd928c88573c740215bb042d87e6c170e5ed18ba087f949da30c7106465db46cda25191384859b46e9a21fe7041b8597c111e093f0b9f830fc125e0d1f0bbb87f64a84251910f675d346b2a21fa70fcb831dc56ba09770fdb82ddc2dee15f70fec9464410ee65510ff287db4740215bb05dd87eec10b61e5b05ad8591c114e1fc706838b8041b2a242d0b3282c0ceaa31e9d06c18590acaa30c010ba09d484ae4159518f7887db4132679810fec9d1443bf217f906878787c3d3e1f9f0b1785c7ce0a208e90ff28c6142b761fbb042d82d6c12f61647068382d64409e0d94ba28d0f04b0a216bf0547856fccf21585186009414418827051a8c894042a0a35f9133c887c5c9f221f2eafc8c265c155e4f91b7808206411d24590b3c8dd644182e3df514fe94644a022739190ca856ec2f76085b04ad858ec1876204915c25d646180279910fc091646a3227dc0bcc8cf1bcde02699186008f7d4432a5d80a8c8c20042de2080516cf85aa47f1e165117378330415223d6ea348c264c2fb60bc71d96823c42c861e3b069d823d416060a5b05ad85e1c3d4e44e10b46592463d4e0b5b069d5e246100250911b2f89e7a91230d1f34b05c2463ffe6710a848c7ffc164273610ee18308c3f86576135f091c44ce230a7f3d1051c46aa221fe7041b8597c111e093f0b9f830fc125e0d1f0b1f85ddc3d9e1fd92a105544618021f6d24f09c0443f4e1f97063b8ad7412ee1fb705bb85bdc2bee08770fec9d484ae4217410f32830642b761dbb05dd87eec10b60a5b0f2d82d6c2c8e08a70fa38221c3f8e0d071700836542fca1e9d04818e51ae02379812808c30043de21fd929e087b9c1a1e1e1f0f4f87e7c3c12162f0b8f98e84199d6be18b7887a4c2fc208053db087fcc141617730b7982c2c11360a2b04758214c178a0cb30fc28b22293c30801060087bc413260bcd0fe68245c1a6e0d8f0faf821fc1afe0b2f0fec82244f1c20ca133608573c740215bb0edd8216c14b61f9b04c385d043cca0af4a270c778c2da578e18f49822443ca21ff30bb987aac15d6089b050e8214c3bca1ead0641824d2aec3367f27309158496c17b618400825442e421650a5b0c7ffccac17361840087ffcd6021721065099b04ccc2367f273091584cac33d7f069f51586b2c21f7d068f565863efa69618fb687f9c106e165f0447824fc2e7e1fbd0f3e8eafa9cc31fff053f87df42c7d6661860087bc413267281343082f343f9a0917069b8363c3ebe087f06bf833dc165e15cf0aec8e8042b7631bd0edd5a186f44240612fd08787cc8420b76a030cad742e3e6420afd0c30043de27ea10f738275c1a1e1e9f0fcf878242c5e0977066782764c7433a010add876ec2f761fbb042d8296c12b60b5b0fcd8321c2c8e09870423830ec1a0e1741130e89672fd430c010fb68264cc8421fa70fcb831dc3f6e16f70afb821dc2bb275212b9085d043cca3a010add876ec17761fbb042d8296c3cb60b5b0b238229c3e8e08870fe38341c5c020d950bf287a7412064bc11ca355c863f36165b06ad8216c3cb60b5b0add87c1c2e8e0bc7055382d1c2fd22e01067496082ea430c0104c98b2042f5217e506c1833a42e822abd062d8596c14b61e5b066382a9c117a2e010ef18590c160616d2bd10c7ffc2bfe0c97055b8293c2b3e09df047f87bdc3d7e08af0be785764a8436f011d0059086f30266c129e05e08617061642ac10c7db413261e9d29808240ce7823946a010c216c2fb61e870fc38ecb47792093b04148796c2cb60a87130e85d029783164339e0c268c7b5d53c18fec9f70487837f4104af5f70618027ec1060b8273c1a5e16bf0547856fc740215bb0bdd8216c12b61f9b0b1d830ec70917ec1860087db4ba821f290b338b3fc183166c18f4985f84100a16510ff98202c14161773047985bcc16160a4b0f558226c2d161f8b05a5822ac2b360a2b0b0c88e7c6d5a0bc50429822cc12697f41860087bc43eda0ca5055282f9c1b2a0a0704838216c12b6163b061d88124c6830af10678834c47b715d41860091504132e082f2aa0dbc04df020c18a2a0c30043de20993242087d8411c20ce10f8b8259c16ce62413520856ec3b76085b052d825ec114e1e7b3c205a9063eda3185060c833a46c59624184c98591c3c8e0947042d8296c3cb6167b06bd82a9cf08321fd0b6982e0c5a75484186008f1bcde023185060c93e04179e6f818bd4976029f030c0125c087d3c2f523df50ba089674553a2b6ca5c0c30043eda0ce91efa87a7414d25d818ba09b6063f36165b042d8796c2fb6093b1d965e60618021f6d04a083504116e15b705ab8c7742fb61fdb061d8216c14b6095b0b238af3c2f76166518c292a0619d21e9cb940c7ffc3fce08370b2f8223c1a7e093f0b9f830fc125e0d1f0b1f85ddc3fb26f011d00830643d9e0aa90bf0820145c9e1650b780c56ec2f76264d042d8256c10521f9b0b1d9cc02d603317f047692402e6030c3b16d754c063eda1f9b0b2d8356c10b61e5b05ad82f1c154e0b4717008fcf2f203177b0b7d828e41af14901844887794fc020b69107f89ffafc0308910ef2879443fe6080b050585dcc11e616f305858362c149616cb0f558226c2c161f8b05a58572c3c5608ab0acd823ac2c320c3917ff856a42fc208051476822641ada0a55051a4bffe6c7e0c050b9c49ffe2de21e510ff98202c14161773047985bcc3be60b0b06c58226c3f1615cb051585684657e15a90404830142e720bb905e24b3fe2f76264d04ad820a41a62354c987fc5ea42e8120ff84028b0b410163f0b0479824b41806159b041948dfe2e2208089ebfc7ffc192e0ab70acf829fc1afa39be98bfca9fc2ee63e7f8ff98b9fe11221e509b3fc7ffc2eee1f7d0f7b4a9fe16160d8b0b6587aac15d6089b050e822443ca2) (ReplayFast.packedGroup 6 0x7e198bed824ec154e1771170085b4c2f620a450f4482c14f0116a198b2382d1c10b60b5b1d31588663eda09930afe877f43c856c198600826d43efa39d90fa88a9042e817819b78082062b03308010b7887a4cb39269e90440832041ac20b61052887fcc10160c0b050585dcc11e60af30b7982bac1136161b059585c6c11d67e090bb682db4143a0a2d049682af410a61f3324745a7a610026369054085a04fdd26ee905b65fba6e5d2176d3774c2dac3ed61773057982bac16567e09050e82af495d30ce5064a5cba63d26092d2fb48269412aa4ce9055e9ada299d370e9064a83394143a0aeb0bb987fcc106a0a50a474d71a4162570e9859598c2415e61ec5060582542bed31e9323b482a541a561773044d88ee28ed31e93055e85af4d6d30a1d0b7582bcc153623b8b1b4c200480125169059285c94112a0d2b0595995a62ee60af30fb585db416da49698696824b4ea515169b434931a42eda0b6d0516834b4125a75290bb9834ac14360d1b3f0482874157a0a95064a856943fba43092e34c784cd8d30af90b91531a610020b6b0fb585dcc15e60b73059596422d0d308010b7887a4c3ffe1e29069485ca414ce0a570f0782c3c3d1e178f06278793c3dda0bed2594932a416da0b6b0bb587dac11d61773047982bcc2de60b0b0f558306c1156081b059585c6c14160a95064a8b0b48ee21ec50b6c82c4c2e267ca931548294417aa0a910404834b4660a08d4b154c315418a21e34be54c7a4c3ffe17330f41532a62de24f290bb682dac3ed608eb0bb982bcc2de60b0b05958282c192a09ad041a951c410114f298696824b4ea5217730ff9834acf2520955054a52ca6197a1fd92be4828b41a5a092d34949d4a42ee645f0ba94c5bc43d260b0b044d8fee2f25316f1188682942d25316f10f4982db416d6176b0fb5823ac2ee608f3057985bcc16160d8b05e587aac1136161b0b8d8282c101208530fc287a4c8ee20a91158187b142db20a51055885fdc2caa1e350b99821e41a260a0f0b9187da4108a1e393c808216c59d557c98bb6823ac2de60a0b16169d72417ed4bc9847d9cfc4a7931da304dc58f26557e1f9aa1e4c5bc412a21e5105f082524101175c9a3b885b642fee17b704a695082b39371c930c49eb242f6d71c9840087c0411020c81040b90a24f5127e09050e9b824157a1ea5054a5eb2610021fff30c487a0414ce0857052b8783c3d1e178f06278793c16020c8f214493c2416d6176b0fb5823ac2ee608f3057985bcc12160b0b0ed5831ac1136159b0b8d8282c585a0bf70bec9d924195a5d490516876d49b124e48aea4d39243d4a16150eda85bc43d260c0d05068798c10c60c130ad88792410a61e510528833141aaa0832a724c2394112976498b7887a4c152a1ea50eda93624f0921ec50462825443ca20be106aa820242d5a1e490b068218c2c26083304295e1263d260993058985c4c3cc608630ee18283c10a61ed30fe18203c3e620d0505d4826e411f60cfb042d8296c2c7608a70efd881245c0216d336c4c291412494d898b7887a4c1a5a092d04aa8d5d410120853052887924a31308630b0658626100258890b40830dc85127e093d4482874157a16e5064a5ea263d260aeb0b7585dcc15e60b6b054d9922285131e93069582cacd913177305798226c3ed664898bb682db4f113092d1dd05622680125709040082c942e4a1e5f044a82cac15e61f6b2784c5db46aea0b6cab84d94243d8a5409050e82af4c6120c95054a8569486116309b8f887a4a8613080104f287f7413020b1305b985dcc1a3565098400988247c1a5909bf0482874157a7109864a82a5413ca15a504c05f826134a16bd054a5b826143a0abd0b728298c192a0d2b059585dcc15e627cb0fb5824b42ed9620985b9833ccf8131773057987fcc16d61f0b110655026134a79f0b204cb0b42fc252f0bc04c591c128e085b0f2d857ec12766009902482492801316f10f4982bac2dd61773057982dac3e160a9b3df8c5db416da0d2d04968fee2e7e31f6d0add823ec17d20ab9067487da43d3a163906a38256c3ef545f185b58bbf2f3e31e93063985af4152a71f1869582cac2e561773057985bcc11361f6b0f8d85db416da0b13049688f12b5e317770626877da95e35e710b7d5cbc63cb674f0a978c7fcc1016177304798292c169629eca678c8644132574f18443856d2a9e3176d05b6824b4477178f1a3b88bbf2b1e31f6d045382a9c10b61e5b05e38251c53020d42afb8c217c17fe7bb0a7b8c25442bc20be12b3859dc612ba1e9ca3b8c20042de20b6b047585dcc2de60b7305858282c12a21e510af082f841522089104048583c183e0980acb8c2024152209ad1b365c5c6135a0a9106b68c9b414a17e7185c3979c610b60926b738c2bac2ee60beabb38c578412a15671840085bc43d26085318538226c3d3609810bb9827cc3fe60c8b11bf87942d8e30ce91ee6531c695021758ba38c24b41065547185f082942c8e308450b229a1c2f0e31647045389e02d0e31e892438c58e411621eb8a838c2244130160718f7887db410da1e190f8187d6412ba0d910efa8302411597bb19f079e6c2b7630af30b8d5aec63eda0af50b7a825743e620ba2a1d8c264c2c660c33057a5b6c63f860a0504195d6c610a6092d1b66596c619d609f30b155e6c63ca208911fc75a6c62e2249b18af082602e3630b8306c185b4c3d3a7eb1913982a9abd63085b0fcd5bac610b616471c665dac614e208f0ab58c21b43fca0c7118238360c3f5a1e8d0bf1827a41af162b18ff28d43285631e1905ac5f2c6180225fd2010830043de21f6d04c987e6c2c7608a70ba088124765a1e650b988b6e43fb6083b06ca8296c3cb617e504c382fec3d3a2b9f05c1881a42da573318b2287a22a6630993043685f6c158e0bc72348823c4765a0cf10b2187c0c11ea1e3b0be48314c14b61787052387eb419197e3185038216c2c8e08a717008e332ac631f952d1882be4487e5fd0ad18c7db43ffe166f06b7879bc175e0c0f0ad787d9c3f5e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f45842987e8c14396f458b5e82af414397745867c82be43fde358d06b75ed1612421e68ada2c7db43f7a4344a5a2c7db412860b430b1e90d163cfa1e9cbea2c591c128e0b47042d8796c16b61edb049d8356ca2095945bb228264ad28b379f05b5525162de25e450f49545162de20b0b06c582d2410115e45855685ab44f694e45840282f12ec8b1e73053985b4acc8b09250f5c859e42c715a458b7882e243c5a0905060292412c48b20490bb850916a5b20a2d0f52888842ed54c458ff982dacbb320950b222df9c4152544458f498274c1a455845a96c8c2e4f30948458bb6823ac2de60a0b12e65011661b21e5b059357e1615ca09ad044a95c643cd957858472832b4181947858b499901415255b85844d87dace7094b85854d9ce162eda0b6d0b7887a4c155a16ad19865b6162d261ef506938296c130d6585b38282f847e8179858f5295412b30b16f105b9833cc2ee60af30ff987c2c12a2250d0f285ba162de209510f2887b84e209668585b587dac2ee60af305b982cace50b5899054a82694143942858b7887a4c7c9a7bf0b642c5bac80120af31a27552167c9a2e8eb242c5e9415294485850e85e9413015885861c87ce2d10b16f10f4987b34139a1e6cb042dd9c4101608f30455857842b4a4798bb82c7fcc521e4258b382c2f841a5a08d4bd82c20043fe60d2b0f2882a84192953058566933e489f14305b7588281afa0b0d5b14409d812da0b1f1104c053416178a65b10bb655416145a0d74b282db014f7b20d4317408923c401d4905869185dd2e20b0a9104045441618021ef1324c895343ea217512d6c87a22ec0b1f9b0b2d8216c3cb60bc705538f532d40b31853bec83062e40b0c01153987db2c40b0a2d2102c2cd4195a1e6cae02cf1bc6f396c05bafc8264a980b095104f087784ace16405b5fc87db2880b1f6d0fcd8356ca9b2085b05ad82f1c124e0b4706a185a4ce7f20a92a7fcc7db42d260a93217c8781c3cb61fc735fcc350c168673f98f1e99dc2a7f30c0118c28306410d25df9843085d02dbf309933f7c9d7e62c8e0947042d8796c178e09270553927e61a860b430b4982a4c83f30c3317285fbe63eda5b79042d8229c95f20b270b938796c12b61fc704838841295f316930549933c4987242f98fb685e54faf20b94b67cd83e418014cf986008591c128e23051802513e618025b79042d858ec114e20492bbc983e62e4e1f271a7c8256c16b60907051d8f5e2aef31f6d04c985a4cdaf20a92adbcc7db4140e09270bca82e542d260a933ebcc5d74167a1e9cb6bcc5a8c19462258babcc7db4132616e304f18cd62f2f31fff2b3c82adc14fe1dff28bcc7d343ffe41799c0587bdafcf31edd0aee821e2dcf3229f0b97539e63e9a31070bcb559e6ab720b97062f85dfc176e54393b9c82d0c3eda47b93fdc8216c2c8e08a7321c8ba042c0e0d07052d82d6c2d761fbb060c820647f8a0b5d3bec879a2ff730c010add8281c1032179505ca82184769947b98fcd8356c10b60b5b05a38a312e7733df514fe990e44b3a0b951fd7876fc3eca0ab11d1a556e613261f4d3b5c8245c1a6e0a533b9c8350c16867eb9042d9f2e2fd731f9b0b238c2646e5a6438bb5cc264ca1721ee704eb8594cee720d4305a19f2e410b61f9b0b23910e2f9730c010fb6856ec140e0ac7060c8206454da0b9505ae834f410c22c810f81542e618027bd906a18803cdc721f8104209e4e2ee730bc72f58948e2ce73099304369ef641a860b4310078249c1a4e085b052d8591c114e098704238f534481e1ef50b19822b2f273228d3dec8350c401e09270b938216c12b608070b23980e2dc731f6d049385c9c10b6095b04038591c120e0b9512ce93f62e47358f10b69548e6178e1fc7042d8796cb87316470f03990e298731e07147e82d0aa87308cd0efb590e66e9a0c00a21cc350c613209270b938216c12b60807301cc241c3eda0b951ee28f3349fb3093d060a5df6618021f6d0434831a45f197bd99438883746af25998a5ecc2e0c16b173d98f5682acaa7b316f105b5833ac2ee609f30585858ac73da0808aaecc5bc43d260d490fc28912c12d969d98681834ca93b31f853cac5c7663d260b130b898208c2f860a1d057585bac2ee60af305b582a6c478a096cad6cc30443d221740a56cc2ad494b172d9865a8b0b2a5b30a2d045a85db285b30ab531045f3663de2163b10a09fa6299b3087b04bd90ac2a9b31f9b06ad8216c16b60bc705a38c604168570d98b7887a4c3d9a09cd05df859fc12da0a1d2d8c82daaaeb316f10fb9833cc11e60af3066587c2c10120c9105c28796286b35d590bf182232bab31e7106465b5662de20b0b046582024170a0c910b2c5e5663d26089b0bcd82acc10a57159840085c94114a0c1f06af8fe82bcb30a450b695b9663b560c6b0eda85832acb30aa70f2d8ade45bf17a598b4887942b4b3082705ad8576a94b33e0d064a9b6641529625984a69c16284b31ff3050585dcc2de60b0b047589e3416d9645985e387f1c10b61e5b0b1d820ec56597059b78083062a0b31f6d04c992f2410b61647045387a742da609033c1059e662d5a2060a3ccc7a4c15fa1efd0faa5ae663d260cc305da5ce66195a0b6ca9ccccf9c3e8d63998f4987d0c11860d12aeccc25542ed96d998400988243ca2799904a85966610b615bb1d005e66615424e98acccc591c128e085b0f2d82f1c154e2e0104a15fa662df61f78af4cc5d0c19fe0a1ca74cc2704130176998fb682f1c2f8e085b052d8591c19f61e9d0b3494f22a5331ef10b1d9ccc4f9330c010fcd821ec12f617410f0c8c11ac9331ef10fe4830a43d1158998400822d4e2114899843d825ec595d50998bbd85bec14720b78bf8cc7a24190a16d2b78cc30141a5a1fe10fc455c6610aa0a34b38cc31342eed471985b5931a4b633177305755ac662e6a4ae8a58cc2c14116209b8a98cc346ccad2171aa18cc7a4c145a176d05b587dac2ee60af3044d85c6c162617130fd185f0c10a5711986788bcf4428161198656857941819) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65753a5a85e34187e3df536c09c164de0250b5040c9ce54efb272050f67824bc2f5e0aef056c82be4100a1e8505e287f2c2ee6089b0f49955d4125a0c6d04298318c2d067958aebac35cc3e7e178d12fe830faaaeb7cb538ba595d6109a0d8d3f9a87cfc187e0c252b9a5c5d657ba3df51f7587cfc2f1a0c3f382c9bc04a16a0aa9040c87b3c12d26bb536c09ce54efb27205049785ebc15de0af90f4294954100217e10b289ed846cbe0cc139ca9df64e40a092f0bd782bbc19220af90f4282f1450961fcb050985dcc12160bcb11f25aed6d36a2049049d8796c2fc272d90b2d8282c5c9e77d9390285bcc2f5e0aef051582be458a569b58f498ba74565a17db12b98216c15de1f9b067c9ce54ce6a092f0f4282f143f96162b0bb9827cc11360ceb042987ab41ad97cb58ffc9fcd4a96a178d3a5acc41c3e7d54b5861f942d43d9e08050bd78f7d4de026d813502542d67bea6f0136c0888b2fe6b084d06c687cfc187e69552b9ad4554eca967358f69821cc125a5e350482828143c0a17af0f6782ea4ca6a1777266a87cfc2f1a6259061f594d62de2176d05b5823ac2ee616f305858282c1012268f0b8887942bc6b7dd50bbb968d49089763586668c41aac6b1fe11827598d62ffa162304195e8d614c66118ad1ac263499aa1f3f0bc682134187e51d512e682f843fe6080b050585dcc11e616f3058582bac1136168b0fc582d2c1156159b047587e246d9a0d6d05e8828746d5a0add1b4f87b3c125e5631068282ea4ed325058a1eac7934bba97dd5a6ea9e6c2bbab41e516069b6529bab16f10ff98282ca4aa17730b7982c2c11d6080906a4835b2a3ab0a2916799bc045d3a3b2d0bed895cc10b60aef0fcd9a814445a73950bd787b3c125e1fc30f4296b14178a3f390acd5b35613c25070a66ac2634f1a974d58fff856f411da1dbca26ac3634c40978d5840992d52b1ab08110b0287e2291ab1f6b2a425c3562ee60af3058596e1281ab77053d2c5fd563f8e1642afaacdbf461b16f5586c19279499b20cb10af48cfba8eab080104a88794413c26d04a5aad5554187e0d8d17b98c41a86ab092705938216c3cb6163b05fd98022aaab2f7328aa96554184a7654acaadd954d2ab1fc510249e02470b951558bed828ec10b60b5b0b238229c3e4e2b38bb2ac8db419e20c71121c88ce456715a55b92a87e9ad4ab15e3053885de2e4ab177d1883549563fe60a0b0bb985bcc11360a2b1a855315619ba09651ca3551567a1a1f6cb22ac5df46dfa385d22ca561563d461f3133228324ae0ab172d04519a762c0ab1ef10be2991c2ff2b177d32ca821b483ca2c0d1b7e8c364164e1e5b04439b654972b1f950ada5ce5618021f6d040c8306419d208e918a65b656852a4494a6cac5a4c1526173d131659656620e1f76a2cac81245c0d7995840085bc412c20d6105b085fc42bce0d170bf385df4f52a098d05c685e9c102e36fd150e5ea5614a21ff3050585dcc2de6089b047595252852b1eb53ea290b12b92b0cad047282db47c820a34aa4acf934c92b54f10f4951256ee2a789586008b9c441ba3eeb0b218249ceb4a085b04538913c14d222f70ba05dc5618021f6d04c994454f3ca085b0b238fbac1a4e1727052d8256c2d7609870b6385eec18326a0505ae87c0c3cd208a30b198588412421df4a88ac264c10da34f7058182a4c7dd6164704a38216c3cb615bb0afd87c1c12760aa7060c85b4c2d321eb30492992642b696c15860087db4f3ca085b0b238beb47dd60d270b938296c12b609870b6385eec1832219505ae85d043e0616210f328f1628fcb0c0117388beb441ba3eeb0b218349c2e4e75a5052d8256c2cca0aa30fa385eec19ba219510a65e796124e4b65045185a4a93cb7c99294c85f14108a4870a0f2dc0943f2256e4af72c22ec2bf6218ca772c2f1cd78a1fc6ab72c7bc41326436505e6820b412120a5306a991894c1ca0c01235282d0c1a861e033ad28591c10b615bb05838249c183231f706108359413a960e5860091a9416860d43067b92d9410b616470b139d6946c2e17410b988ae1a96cb1f6d0add82b1c682d63658b4889eca86cb7e6532829b014f7b20b4306a18803c124e0d270b938216c14b6095b045385aec2f766a0531e25f99610021ef104c985be43bf20bf9057385b5c3c1e161f044f85a7c2f3e0b53379282f24924a0ab523128333c100a1ed9235282d0c1a860bfd0441926942cc20a6104c082dcc19e6177305798352c3c9673a50add85eec10b6095b0b2385c9c613173a5840c8306412d20aa9064c85c643bc257590b0c5d6963eda30990f4e85c9c1a7a095b0bdd82062934b17e132049cb64b30a1ff3040585dcc11e61df3057582d2ca54a0976a352c2f1c3f8e5aa5842d8796c2c8e16272e1254a9610020c01320483264155216a90f5483064130237bd050e85eec16420d6904f28568412b617410558830ec2e6208f0b792c30043eda0d1f2b12910e41a8616470f238216c14b60a07049387bec3c4e179505ca82a4c3cca093d0ba087f9410c21fa12de2564963d961dcb19fd52496fc4a15af0f519a814509e1692bf12c591cd80a085b0ad78249c6f655625bdec948e41a3d46259a7b85a4c152658250b238216c178e2cf706a150896124216210b7a570963eda0bbb059382064152630d9145e85cf43fc55825b2028eb34445948258bb9925a2e04b1f9b06ad8216c16b60bc7049382d1c66794fc58fcd8356c10b60b5b049382d1c61b15bc586bc87f8ad78b085b0f2d8591c164e30d8b1e2c7db4eb8a244ebee2c30043de21f61047082d42eb8b3fc51ea3557163de2099305e687f3418de1ea336c2527163ebe28bd04f7547161a86245904af9ef62fd8b0cb5144757b1611d64284b762c7b6c13b6085b0f2d87e6cb87146c58600897243de15ac58f028300c10654ac58f4982bac11367f44b162c7cc4c48942c5bb029931410b61edb05e394414c9223d4cb262c58ec114e51052d2c8f532d18b1fc320625231610b615bb040c543161ae6177d0449503161846) (ReplayFast.packedGroup 6 0x1fc70b938cdc499e21642b26ec34ac165678dd8bb982bcc3ed6635ca46edac64192a0ae535b65837615d6420d0b755fd76d90a41cd334285db416da49690bb9834ace5097b5d8fd2876741ae96b5da18c9c76296bb1e8527225cd763dd23184a9aec2534187d635d8b9a91cb286bb1e93044d9c56410c60852a6aec32d49a1a1e50aaaec5f0c9289655d8f9a903528abb098d0bdb823dc1aee17a70fcb87ed419ee09770fec93e7410ee4a5d17008229c154e085b0f2d8281c128e259ca52ec77dc18e61797057b827dc3cee0b35342e8264cee720b4306a18240c160616d937ce5a1761326773905a18350c1792090305818da7cdf3b749d063b53e7617920cb538ce876dc2dfe0bff042f87b642fc20c013b9c8c67c2d5e659d05a18350cf0e2085b050395272cb3b2e01045382a9c10b61e5b0b2d9fee2e33b0c730bcb82bdc13ee1e770f6c9ea74ff72085b0b238229c5c02332cbd4ec7e6c2cb60d5b042d8796c16b60bc7055382d1c6d3e2e011aa0831dae93b0b83391c552762f2a259d05ca87994c5620b46b44ec581c14b6170704c38289c813b6bb10f6a5fc76119a2a6caf8ecf9b410116f1d8fa6907929e3b0ccd20f25dc763fda7d6d0f1f59c76100a0af90f428b29ab63b0aa93902825a4476d731d863990b647c1a636d370e8593cb0316d1d8b7887a4c16160c8b291685dcc13e6094906a582dac3d36176d0f568214c57da0bd30b8c5b87610026fed3a0e930743f9e6a1d0f289b35412a16a1d8ff98282c2ee616f30585823acf83b176d05b68d4b42de14c1d868c9afb2e83b6f4535b692b64152a7b0506058282c2ee60af30b798246c2e3608eb3bf682db2dfdb15ed0476953b2efdb1e93050e92cb418ba1e133db685c4ad7db08010b7895c2415da59ed0f28825442bc225cd04c082a842e22089504048de7c988959ed840087fcc10160c0b050585dcc11e60af30b7982c2c3d56160b0fc585c6c11d663990bb682be413525ced04c08fb5c1a5a52d90518573b62de20d2d040485c44bf0954ed8f4982af495b20c9524968202c18160a0b0fee823cc15e616f30b0d85c6c11d61e13058985db42ba66c68bdb6c7ccc5b995b6d965391d52d6db080104c082874de8a6484b1b6c2bacf81216eabeb6c7a4c3ffe17ed040e833f415fa16fd0f7e827f42e2e1f370fc785a7c15be1fbf0fbf833fc13da7cad057b8200498da6a6d0ff985dcc16e66c6cb536c7944cb0a16f13882820043e160af306799b1b6c10a0980a636c20041402486d06398b9fc18160af305728f23290db42d91f0692eb43b9e3e7f0bb982c2c3d567bad0405823cc16963e6d2b565eeb62de2095125568e432975b4dad058585dcc3fe60b6b0f2882544cd5a176ca6d6c5bc4cb0a08090b88879443fe60a0b0bb985bccdab208eb0b9782db42d5a0abf04a68f7d4ed5b5b452a1055ab6b2e216f0b356c200413020aa104aa82252d55b6e85283852ab610021e5104a885c4413c20980be56c7ffc19b274ad0fec87dfae95b1fd90fff8313c133e1edf063f8576417b208af0be7966149a1a4754bf96c3064efb20818b796c3004a7f208690b4685e842e81472d85858226ca9095b2d84c98793462e14b2d8400914b4aa5a0a95064a82bcc2dca1ee5067985bac8909552d8f8587dac9709452d86959c3541655592d8f529a8b4a5b1492d84009b8b4152a0aeb05d285dccf60a0980b716c2004152a0c9505d287694130209e5050e568b62dd21e9cb516c2254f05a0b6ab916c31143f59522d85858322c2ee609f305b587a6c7c9a0b6cba16c590c3eda0b5d0b4c87c0af05b177304ee876ac143a1d9d2c2282394d731402d8add8c33417755fcd84c982e1c114e23af0b6955f3611ca22f8b3e6c5dcc15e60b0b044d92352d79b177d21ea52f3619aa0d2d049682024a39a0852bee6c7a4c10a61ead3cac53736b1320a1cbae6c308c3f864ac4b2e6c5dcc15e6089b0fb599252d39b0803060192b14999951cd8b9987924126941cd85b9833cc2ee60af305b587c2c15364284b366cfa3c2b7546cd8b828b7b2f59b1797047b98c32d59b1f6d06c187a742c063946b166c7db43b4675510ed18568c3e054ccd85898344cc7321d9d0b91513362c6e168f05df859fc16fe6885238c828fac19b530d060087db4103215bb0edd82eec2f76085b052d8796c12b61f9b0b1d8321c2c8e175b059d8261c17f608870fe3830ec40923b730466825342f6a6e4d049299134af1a1e9d0634829a4567a7900b726c30043de20993043685f14148a0c450b6987a243e5a0d3131228292410e217410b08828842bea0c330ada92d12c89b1f6d049295e343d3a704d31629e402e09b0c010f7885ec410e20b710f4485d0410920b65069055e363de2099339c69e404a13217b105f19fc62e71b09930b8282c142da60be33e6c576362d321642b6c6c206418021ef10fb68264c2b760bbb042d8796c15b6097b0b7d8591c17f61fc70f4e8360c2c864a0d046c82c0c153216d3049282f8c3e921f790ed083642c51b09930fd48240ca11a09a305f485b4c17760b830f2d9fd52f11b1f4d11469b7e42d6a6c1523f2542363f52090305f4876ec17760a5b0f2d87d1c110e1fc7262a51c363f6608730fa285b142b8a5255260254c36918a08a6b186c2bdc13ee08770bd38b0b49a1b1ff3050585dcc2de60b0b044d97b12b21b0b8d3fca5a4362dca0c950f6e83032a21b0cad047282db416d61f6b0bb982bcc3b560c6b05958f2343b6a57850f6e83252941b1f69042282d62a41b0b730679908362ee60af305b587c2c15365484ba06c7db42c8608d9048192a02f01b62f50fc682e34189a7bf535fa98036620e1dbf37808f7d4db0250b539ca830bc15b216aea3fac21b42b697bf586b9897f43b7d6bf5988382d3c3fbe1dbf31fad17d47bea6d813780942d4d40a0c2f040282dbacbeb08f9040f517d610023df51883876fcdb0270593780942d4e72a6a05040c830bc2d5e0b6f39028207c3d0a08f9292a8c29c8eaa72f58b3082984130162f58f878297cbaea))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eff06b987f642c86567d23b891c34e5b217e10fe3952543fe61e5b04c685dcc164e63651bd99c30c2cdd55e38fff8bdcc3efa1dfebcf1c7ffcdac641e32f71857fc149e0a7f36d15078e2e9e17ff323157b8e1ae65123287e830043eda64e30f94822a43fb2470d396c85f8417d21ff30bdd85dcc12b663650b939c30c6f660c0eb271c30043eda0993323185b0c3d8609970f8987f648e1a72d90bf08249c2e4e1ff3042d8256c2ee61f9b0bdd98d94155e70c3060c820641ade7d638434823a42e816d63860087db43d261fff065285a9413be083f06b9959f48ee2470d396c85f84c92a1ff30405826342ee608f3052598d9416961619386188e7c175e08531bd987a8c3d5a0d2706b68296c185a0987057a5918e3ffe6da3048b834dc14fe177f0fec835ccacfa477123869cb642fc264950ff9826342ee663653861831bc6f6609270b938216c12b61f9b0b2385eecd4096da38fff9dc8c2f66162521518325c156e159f0eff96514114e0aa7042d8796c2b76165b04a39ce54fe5a0c19040c822bc3cde7205040282fbce5471e85047c8c29cb6d942a384c9835cc2ce6097305cb8317c176e16d3396c85f84114e0aa70ff98216c3cb617730add8596c128e636539ca85abaee471ef104c99ab0cea4615f905fc9cb642fc27705238687fcc131a177331b29c30c683a15aeba91d648c3e9a1fff0fec82adc82f159238fff9c48c156e5178b891d408ca2470c010f7887a4c13a21dd123869e3c42fc24771396c959f4131a1ff3040585dcc11e60a4b31b282d2c2c3270c311cf87d5c10a637b30f5187ab41a4e0d6d052d830b4130e1ef4a811c30043de21f6d0f498264cf11a08e1067091c342fc24771396c959f4f1e21ff30405826342ee608f3052598d9416960b670b0c9c30c473e1f6704298decc16661ead04938349c1ada085b052d830b412f6164704538269c2da646cd0b018210c98e16ac38fff82e5c3bfe0c5f05db87f64e5b217e12fb891c343fe6098d0bb998d94e1860b6f0efb9230e7bea79dcb861c2014c8122d9f04018300cf1c15f438fff9510c2e9e083f0bbf82e5c3bfe0c5f0f7f82edc2ffe1f7d0fec9190c8f726d4304c69790ada871f6d28a18591c10b60abb0add8281c178e0c1905a182d74b3f9514394628216c2c764e432f21c7cd48e1a78f0a721d12f4b80a20491e3688d728c871e2517008229c154e085b0f2d856ec2cb6094739ca85abccaba098d2b2c912f2a8871fff17b99bc0c2bfe0c97055b8293c2b3e09df053f823fcd70616252ca28229c154e085b0f2d8596cff720acd0f7b5ae0e3ffe7979051285764115e1ef7060087db43ffe0acd2982933e4d9f256590f3796de42d260a933c3e8201410b61dc3217c82fbc3d7609070683823e43d0a095b05ad830ec3f760cf1057882f4450960aa90ff485cf42f421de8a641c5e846a8974838600856ec140e5b79060c820642f2a0b9505a38248410c2350ca041c306410325f038634968b2de070c010fb68264c1ae672030f94822a419520d0f06c78213c1a9e091d0fec82fa42b761dbb05dd85eec10b60a5b0f2d8256c12f608a70b6387f1c2e4e0b4306a19680c1a0616d30b59856cc97b20a930ffb82634cab95a0384c987c0c18666ffcb901c30043eda4ffd065282a943c3e1f5f0b6f85f7c3fb21f4d2201c264c3d2a0a070f038241ce007085b0f2d8256c114e1fc70b93927e2dffb1f4d0b4953ff63eda099328fe857f43bfa1f17045b8787414861fd905e385f1c3f8e085b052d8796c3f3616bb05dd8781c18321f4d2cfec3004172a179529fc9ed12a3fb1f6d04c99cbf42d861ec30ba987d4c132e15b728628249c10b6163b0afb88124eaf972fd8f7890bf415126f7ca17ec7f643de20993247e85a243bf20bf904eb82d4c12ee0acd22029bc9291fb40fd069b9bc72a1fb72d904c69343281fb6df904c682b348ef96f7d8f78832243f4e0acd0fec9b7e28efb1f353d665edf62bc60a71322282a3296fb563504045cdf63ffe0a4f06b985d3a86fb1f312ae25f5f62bc64d7caebec7ed482f96d7d85be8223a9afb447d352a5d5f6159a6cf8aabec7d343bed657d8f12959645c01797d8f4e8360ca661697d8be89bc6292fb204916d79d9f43fc60a92a0bec35cc620d7e7d8436829c42ef2722d05465d9f6e2321ef0ab3ec20042de2089b054d87a6c2ee60af304f987fcc19e60c8b0f288973412a269b104045d1f661b27eb12d96591f64fb60992a23ed2bc41525787d85499d5e42d25687d840085bc48792080906b685c4454f60b6aafdec5ff410656fbdbc468d3dcbea977bd9a7b8e804cd9a3eeaa3dec21143ed23081314692af2977b0c230b9c5cef62cc67e79058958ef6146a1e3532de82f742e660a1d3adec344cab7b1d9d0589596f63d2608532a4a824b42ed608f30f15822ac11aa17550bfe82192bd7b0b6d05b585dccdcb176bd8f4987fcc141617730b798226c11d66488a55ecc204db1972bd8b7887a4c135a1ead13da5f2f6196a41ccae5ec7a4c10c60a63042982f0c143964bdb46287a4a897b335d22ae8ad72b17b092504c9826e4157215a32f2c858e2817b16f105859c414722d6f3d8fb6831f41afa1e9cab9ec7a4c2eda33c505b65ecf65c0208a705538216c3cb615bb04a39a812867b1e930fe985f4c16a96d3d9efa9b60453fa31811e66594f6c8b23df50fbe9b60453fa6219321c5c4f62fb65155042d8591ca8a97e3d840082bac2dd61eeb0bb982bcc13e61ff30f8587bccd47b6aad0f28528f6197a7f5d1846548f6db622acd066a9f0f63d820830ae1ec2004180216f10f7887e6c2c7617410f4482c842c920981378c82022a07b0c010fb697b741832081910ca94f7410b61f9b0f5d9ce54e40a17410ef4824843e7a0d94a9eec5f6c3d0e1f87057888124105217c9049d91b143cb60a87130e5e7763e625edd350287e6c2cb6085b0f2d85f6c127646dcaf6ec56ec2f76085b04ad858ec187646dd902482bc2f5bb09471afa8b3cad5bb15bb05dd85eec10b61e5b04ad8591c114e) (ReplayFast.packedGroup 6 0x502b0fd3524ae2db21ed92ec9544ae10e61f450b62877147c9a5255044d8326c3d3617730479827cc15160b8b0645908ac17c272bd3a15508ae2de216513db082a4496fa365eba15c20042de2085105f0857841012365f0f9082d22e05717e12be5540ae3f6a3106b015c266c2b361773047982c2c1136176b1ba955f2e1002525518539ef2e2ca27b610b4894644130173cb8fd9821cc3e8a16c50ee2949549ee16dcb860087bc413261fb52c79826343fb27cf33ba5827442ba21dd10f84822242b6e0a09041b82e34146e1f97389e96bcc3ee21f91061285df4beaa4ee5339c8249c1a4e0b27042d8296c3cb60b8704c38269c110e47f5382a85b4c49721643056a85b542de97f4b8fb69c6c413256f4b84c093d2ed2fa0808bba5c7bc41326530b0b4485be42bf21df905fc85fe415ce1ee70f078587c113e169f0bcf87e7c3c120b090b2982d4c1a3e0b8d0b8f825dcab1617150f0a82c543eda1e930fc89544c16e61f73067987bcc2efa1773047982bcc13e64fc51c0e8b1ccfafa09eb0ef582a6c3dd61f6f047c9062c6e6e08833a458591c3c8e085b052d856ec124e15c718c2830642d260a9304b4834f415521dc30bd1828f472ee0a1d066787974100a1ffd18539d62e1b0a0852aac5c5df4ac260ab527e28e07458e67d7d0fb7823e4cd16418b8f6c9d64c199e15bb1a7b8216c2c8e30d8b345c7db46e6e748b0b238791c8116085b052d91c342b7615c706678c6141a7a3976ba45c7db461b276933ad285c9c3cb6161d04ad8771c2f7673950bc15022e3eda16470f238216c14b615bb04938571c630a1693069e8770c72ee20ff066754c2e3eda09932c8585b0c3d86175304cb85cfc19260b8d0adf8babc2bed590b8f788264cade616cd05e685f343f9a1617048b87a3c3e3e0b5f0fdf825fc2c7e0b8d065f833dc2e6a5c0ab905c300415e20cf10b989f02e18e21740ae05c5df4f6fa09ef27e292fcc61b259f30b938d3dcaa26095b0ae782dcc19e617bb0f6c85dcc15e66a0539ca87f2c15360c6f05978f93411f24b5ca5f9c30042c8e1e47042d8296c2b761e870bc383064630a79f30ba0821849da179f3a11283002b3e730d90b938d3dc12b615cf0bdd87b64d40a7395063782cbc100a72a2ab79d69542efa7a932c8685ddab5e708a705538216c3cb6092704a395154e8f97cf3846882e9c2dae1e370f5b87f5c171a0c37322a85e5ab1e750730fec8264c81e617530bbe9aaca81e76bb335b99d5cc2d9a16170f4787c7c16be1fbf04bf9b5cc2c7d6b738b7c82b9c3c1e161f044f85a7c2f3e0d1f36b9c5cd4a41a5512bab9c5df482e649730ed382f5c126e7173041b525ceec6a5172b8b9c2ad4ece55173847b87cd4fce5417384db9d6cafce774733b398769cec6a17a6bb39dc9cca5a67634b339c2a6cd0a546738ad2823043e2a1edd2ba992f32e4e71e770bbb82bdc100232b7053085edca41a0980ba39c2004164a172504f38307c11be16ed0ef69814c14bd5073a7d982f5c2c3e0b5f0bbe9d8d41aed4fb3add98347c611a08370b1f9d8d42eed5bb3a1d99aece11a216d70f1b85df4ec6a1796a1d9d56cc136e179f04bf85df4eb67763504fb556cee3665eb30b7c87b5c3e3e177d3b1a879dae3671da70b0b85a5c3fb20ab53dc957ace3f220ab53e569874c2efa6ab33a59824dc113e72d2b559c7db4132616c30f6187d4c132e15b70afb8224c199a2bdcba59c7bc491665933064487e9c199a7254b459ddc14826548b3860087bc413a21dd10f848295c3e6e1781050487e5c199a67390fca93434e5b209573a998591c5ce2085b048185fec3d0e1f870bb288192ea67086d0ada904cc110e4045051b564cea26646330b4f9d8d415ed51338f079d8d42f6d4133a886832b43e8a16c50ae287714a45a30a73fa9518ce98660ccd04bb87e5410da630d268691b4c18ee3a0105dd9cbc491a54c338f788264c83ca75d33b498796c16f60aa70fca9774c2bf21df905fc85fe43c120b090b2982d4c12ee2c731c0e93434e5b20ccf1a7b8c2646e6e23e70b6c8c11c2c5d5dd398838b96469ee630cbae9c591c168e085b05ad856ec1ab61f9528e99dc545ce151d3bac99eec2c3a70993048b834dc1afe0d53067b85df49e3a0ccd3d6951b4e2db27ec4bd69c21b4972a1f072d528221ae5a77635047b54b4e199a5e92b169c2ad4106d42d38f90824d4121a1ddd3e545334e2d221650ba69c58ec1276085b0f2d856ec2cb6094711165234e2b760bbb042d8796c2c8e3d2cbfa9da8f410015f53851687a949aa54f538bb982dccaa2557538fff85674143a6e710f5e56d4e145a1ea50baa87cac1156177304798226c2ed63e4d296c5354e10021e930fff90814195a08e505b585daca45a1f150bb9823cc3d560c6b060d8246c1136168b045587eac2c36159b1f2695c4c13021f210b9082434126a17330f6e87a0c10a60a1d05b18588c2b3a1e85156694512d0a73e4d2a965214e1a56290f1b3c5414e2e420980b029c7ffcc9ba1f150f5e82facf1ba1feabbc9c2ce4756e1fb8b3c9c76ac841a0baabdc9c5bc417e20ae73cca52e4e145a1ea5212282dd47c9a34b90bd55764e16ce096731209a902eb271ed90b6c8333c7402162ebcc9c56ec177617bb042d8796c12b616470fe385c9c8f095e938f7887c2411124a92bb49c2eec164e3185278983062f5276add18c29924c18314a938fcb8c774d5ba17db051d8c6141832085b05ad8591c3e4e4f12b249c3004f5ba4f13049387c9c10b60b5b0fcd858ec1476204905789320c19e14f13a6ca87db2ee2708e5173c55c4e100216f10f498330411821775066a8274c3b3a4445042982874d2fa0c8304b19276410115513b97a82002ca2709510516897342bc2176d34a29a1f2e22760dd326e9dc143d4a79b1054a87714b2594e138429998d414395613ad0987ddc3f4e097735e65684e14521ef104c98c41c2bf21df90f7385c7c124a2cf3202282feae8270cad04729a434791944138fb68264c3ffe0a152fa1834d4abc679e30afe877f411fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad2d838d3dcfa0e1693054982a8cbbf615b9047c9641cad0f0c010fb69afec2b7617bb0fdd8216c12b60b5b04bd8591c18760d07184c87a74167a0d950f32833d42e820af1047887f1415621da13a0682cbc2db216910f428a23c3fe652550bb983014161663daad83c573cd3f61ed90bf0820143e8a15c52be55f41e69ee169305498770c15465dfb0adc823e4bc0e59078fcd8356c10b60b5b0add82d1c18324f13040c5781e10020c010fb69afec2b7617bb0fdd8216c12b60b5b04bd8591c18760d07184c87a74167a0d950f32833d42e820af1047882c843f8a0ab10ed08d97ce81a0cc10af082b04165e16d90b4887a1450961651060287fcc2ee65144b5fdc7db41032222d0b9e8791c3fc60a5b0f13577ee13de49c504f18591c10b615bb060c8206415d22c80b4fdc573c3db217e10402993ec10b61f9b0bbd85bec100e1647051c933ecaf9608f904f792714490e17270fe28256c764e17bb04838865461154cfb8b429fdece1f60b2eb27dc56ec3d0e09271d2383064f3e631f6b87dc21ec12f616470f0c93deafef716911af68da0c1ad94f7bb9ca85eec12b617273c6d51dee86fa0c6ebdbdc32fc9f8a557b25f98573c61b21ed90bf08c67c2e4e0b2f04ad85eece729557b86008d3dc152630d90f718591c3c8e085b052d856ec2f0e0c19040c8b20410c217a10646559ee1326447b0fa98265c2b6e15f705668a1cae4f70c010546822343f4216950ba08588413e94c7b860083064103208e9187f511ee100216f12c8d9e6ec1502168104688334415a21ed10b6b82cdc2d6e0c372ddd826341b1a417d0bcb56eee195a4e7905169135416d6176b0bb9823cc18d60aeb0fd585834141a0b750fee9c6eaf37761bb04b08769c15ce51bab8ddc7e94143951bbb9ed85e9ac3774ebb0f0b824dc113e73db047b53aeef57616f90b7387b5ce7b61e76bd5dd0aec14ce0a570f0794aeae57771050b2854aee3fb2635b0bdb50aee80765b5b24cd91cec2c3e179f0b8f87f643f220cb5065695cecf36247712b3e99cac3fe63e4d068c85dcc1ada5c3b3d6d55cee3db216d93d6d51ceeb6761e9725ed56ceec2760cd9249d9cf6c3db216d938cd9bb6afa7708012a9d82f84ac6a50710528554ee100216f1205e820243d6249b138b8524ee3f4e0acd356e9036ac2777e3b33ed87e9afc77719b281d94f6c3eee0cb52b3e87f647c9a788d065691dc4f3620d1906b687fccddb617732e1dc5a4416160d8b046587aac1236179b15e95e0ee196a567d26ae934347c9a6512a81dd75f41aed603b8ae29cf2a80770cb537ed5ff6e2b763e8f20165bf6e8fb60bd70b0f835dccfb70acd281551f6eb3b61e9704db85e7c97b709f739edc2b34a7b71fd93d4958f6e2de2080905c294512bbb7080104609206a9bb708010f4987ffc118268daa2edc20042e42575aacedc7e448eb60cd90f6c85b64f5b61f4d2b6d87e5cddb71fa7043b9def418ed56db85669ab74a5a640dabd6dc7bc413261df90bfc87b9c13ae0b090667858bc69ee1f4d1d00856ec10b6097b0b239e36e6132304717c35a36e198216c1066a85dd43f3a3304a06dc30043de27a930fb08238419c2492aabadc2004194242d2a3adc7e5486b65b5b8b8b87cdc2d3e1fd9057b98d6e159a7a92a1adc7bc43eda09930fda9c66c93361fd9342d857e43bf20bf90bfc87b9c3c120b090b2982d4c12ee2c731c0e9f9ac467a37373ad28591c3c8e0d47042d8296c12b617db055d856ec140e1e870fc38571c2d0e3185060c898741a7a39770f345a16edbf2505b3b1a87e9aa0b77a9311469e234f12a0d191a7b82c0c10863eeb0b238251c10b61e5b0add8a39c18f60aa718c2830647402735d048c991f412d21699063b9406c2cee16910f428ee1a93371fd928cd5c66e159a557ca8cdc7e5c159a5e92a0cdc20042de21fff380d99e4cba562efd05b585dac2ee608f305858362c3d560c6b060d8582c1156161b0acd9cc6c17c215e104288e28c1012365f04d6832843e420b49051a824d41a8a1f852aec831543caa1e830eee820cc121a1e231966820c416e9731b840085bc4f6c2165132f58d97c15220cc10b60820242eea0cd50fce96912b2371ef104c982fd41a9a7d2b0b7c857e43bf20bf90bfc82b9c3dce16d704eb8783c2c3e089f0b4f85e7c3c120b0905a99f1acc4d61fd93f35834d4136a77eb06678d3dc61b2164732cc8f40a903716c10baa5c06e2b8a512aa80dc5b842bc2365f05908b20418322a2d0f4c5dfae2fc209773ebe87dbc87d64d0d3db0859446cbe169128c88b1ca87d775eb0fa285b142b8a57cb16395d7ae83d608f91639597ae16d6176b047585dcc11e616f3058585a2c1416422aa0f5c5bc4b1d60a4d1639879ac12d60d6b040295f2c2ee608f30579826141b0a0b0b044d85a2c3c5608ab060587dac40ea08090b28835b4d2fa238eac75c28b4c0567b6b06b6955ac135a1ead044d87a6c57da177304f987fcc15160c8b21155edae16d6176b047585dcc11e616f3058585a2c14161651211582a441a8a53d8aab5c7a4c1ada37530f5682c2c10a617732d628300c3e560a75066a5f9ae3eda799322029f6ac18320d270b938d3dc14b6095b0b5d8241cb3fa08dd0bca589ae19b2646b0fb65f1ae3eda48ab3ebe87dbc8f560cd93235c5b643db2162f06678e80469ee15bb0edd82a4c10b60a5b0f718591c3cf61e9d048187ea4133147abb39585f6469ee0a930bd19f6ac1a6a567d1f269b6aafb5774831f4793fe2db5708010b7887a4cf1e247713cd89f8f43fe6080b060585dcc11e60af305b982c2c2bd6168b04558566c1ad61feb05269d354145a0d6d04d687ab41012085305f0824143f1266352b1a859d4143a09810baa8779416d217d5051e522ae3fb2418b339591cacbdca085b0b239da4c3cb60cbb05fd88632ce574413066751cae136a74833cc99101410b61647111654cae17d667cd0ff550cae63ba1f96be95c7f64ca555d2b8bd587eac2ee608f30bb591cb2ca57592b060085904d255592ba5499bef2d257) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cc1066a5cede3b6a08cd26db82c4c1a261d9d3d1a97a629b6f1e932e5e8218c14c61713042982874125a5ac50ace820bcdb620d6f05d487cc4bdba0c18a75bc28b4cd6e555d0b3659ade3d260d130b8987b7410c64e12a55bc5bc412da0c0d05b585dac18ea177304799e5642d1655d93923592de3eda09930fff82fd4c2ae54370b6187b0c138615c30f2993cdc2bfd6f37845a9a0da9e6f0bc9065a90024a6321fd923eb85cfc169a1f7d37808c61418322efd05b585dac2ee608f3044d85e6c2b36086d36c0998dc10b617db0f439fee4ac2e3b2d0be4878ec14b61787052387eb4e4f566378f4985bec170e0c473f3e9bcb43fde0d6f298b8344c3f860c23042982874190652d6aa1bdaf5cc86f08b523eb510de3eda31852f8183062d06f60371bdc9fd7480126f44b01bc2c2c3e1617730579834ac19e616eb3f049bd149b9947d785e49f2f4aa265818b5ebd175c19b253d6b9ebc2d34a6b953d78fff87f6417b215d90be7822bc17920cb52aebc5f849a1a4cd2a2ebd935c169a6f011e3795e5cde7a7059040c82f24196a1fff2dcb9b604a1ce7f2d39ca9c8142f9e1e6f1efb822bcf52e0beea96bc3614e7b162d785169265cf6ba0a1d0f6e85b741a2617c3386b5935e3ffe0d3f05e4832d49a1a535d286b5c35e2e8a7dcca86bd655cde0257972da28c614e0b250b50f6785f842ca273573ccb85ebc409229c935025cd5e100a6d8130739c814125e0aef064887a14a7b20bc5268282db4904a1fcaacabc7b642db21ecf049795e5ced59615784c683134109a6e56af2bcda7cac616e578fff9bc0478de1f912bcb9b15c2bfe0d3f1ebf82f24196a6d8128739839c7bee5c579b4f822bad8af0bc90fec83004196a77970b9f9b6043efa0819060c9fe5c6d3e0aaf3eb1958c2ff2f1ed90b6c820bc98f60aaebbcbd1e5ccd2d579784a38d7d48ecd479798c096e5af72f539734c856e5ed3225397369e52e5ed322653d29cbc5cc4a0796397a98b9d734b1097d978b828568c3d716d97ada29a65c183208190f57829c4ad2d79978bd796d14d32f519735025265e145a6b5cb8cbdbcf4fe5951978fcd8febc10b60c710fd885f6c5e720af0bb4bd6ec43ed556979fd79c812cd2f0c4d244898bd2f52f17e1040287a14af954a978fb687894145220491efa8a7f4da7a163b154e9f2c410b61fe50638836542cca797cb44bd550418014897847487df4f03150978fff9a39c3bfd4097adb387bfafe2f1f7d3f6057c5e1a621731236253c5eb6ce0b96bb8bd95f446b95717adb385fface2f1e4525ec51c5e2e9e737d3a0b9ff9cdaf94b178fff9185c1a7d53178f49992f42cc60c63050e8214c125a0a052fde5545e3ffe7a17044b5145e3d260d1b364485c6ad22f1e9305898346c2e3617730579831ac11361f6b0b069e2242ed9561784a68ba74874d4617adb387cfaf42f5b6706cb5685eae7a0b12b50bc3004fa0a43053fed85e54172a08190532977e2d82f0bf332e685fcae82f081337f39c05cf9ce0c010fb687ca411520be8b80bc264c2b760bbb380185eeaffcf0b8d2e7382a3adfcf0d3533f382f243f6e5b66b3f3c30043eda42e72f7382f24b6ce0b410f94822a42cce1657062085c7417d215bb0bdd87eecbdba085b04ad82d6c100e17270683830542d260cf506ca57b9ef9ce1e2906338315c121e170f04c787e3c129e0a8f044782f24834d52e7860082504f9cd42e7ae739f39e17925b66ae73c30043eda1f29045485df4f1ce1fd905f45e39e2b7649a70bdd5a39e3ffe5b6704ef9fd9aa1cf0bd920735839e2bb27394a073cf0b410317f678fff87bdc7bea380b0fb6821f412fa1e9ca3b3c591c4d3a2438adb3c30043eda0d73221383494194a0aa50b528579c17ce1dd70beb82c3c143e1e1f0baf87d7c15be16df05ef85f7c14820b1d0f9a87f64ed4e177d0fca9199c199a0b76a333df69c12be41a70b2f82ddc1b2a0a070b038781c120e0d07042d8296c3cb6095b05ad8776c2c7616270b6382fec3f8e0c3b0b9387eec40920a9306788264c10320c1904bc87f8c12e20c530b599d0b4441d73a7ba09822543d4a1db4a1d3d8d043de17da78fc882ddc10da55a73fa0856d2ab4f1f0704438216c3cb608a7059396cb2934f085b04ad8229c2e4e5b2ca0d3c2e34cce60af306799544cce4d76a78bbe82ddcd44e165f06669249c8e4e772705fa89164a38a0b4305fe9129c16065fcd042d8249c62925b2ca253c5b3c3db2470d396c85f843fe6177331b29c30cc8120baf0ffc87a8c944d772784af82e34ce4f7113345951c9eaa260cf3057982a6c7c9a432704af82e34aa59432785fa8c52448b251c52d9682d0c124e0d27042d8296cbf9a098721d85249e13261fc506128812486aa163b069d82a4c2d26085b05ad82f1c3d4e0b4320fc8350ad44f0acd22015289e3e6209f50f438261c1b0e085b052d82d6c2ef61dfb069382becb0a944278fb68264ccb8e1f1d0afe877f411a60cd30f8b822dc1a3a09530bbe99f1c199a16f6b3e3d2f1c2ded47c78f6c85b64179e4c7b0f9752f1e3fb2164305e387f1c10b61e5b0fcd858ec2c4e083b0593925f2cb8f1ef104c99b72c142a0b7d2b3d85b34179a17cd0fe682b4c2c2e09170f1b834dc3d1e1f1f05af87efc12fe0d7f0b848294c1aa60cf705669291c3fb20cb53e5e93434fc8e1dc5066287b143db216d90ae782cbc69ee3a010b4982a4c2b760bbb0ee18216c3cb62efd0fcd8591c3f8e0b6b0bb59891c2ee608f3065f87aac18d60c1b0ae5832b4d28e477b24e28a2f415465686b4a3c20048bb60981066082b041972477abf23db91cf3615e4785169066adc8f080123bd91a94f48e15cf0bf09ef2af48f557b3e83832b4197d4a478fec9491ae48f58d504045491e3f6a5d86b123c30043eda1ed90b6c8573c165e34f71d0085a4c152615bb0edd85eec3f761ee3042d8296c12b60b5b0b23879ec18760d070f4e8240c3eba175d06ca87f943e1a17410678823c4184a082105cc5761e9e3a0d350b5a826d48ef61e3923529edec17ea) (ReplayFast.packedGroup 6 0x1fd90fc88d9fc897a1f6d21af8310c1086535f06c182e0cf1be3a01043b87b64bcae779f226fd797c3d3978df860087db4132615bb0edd82eec10b60a5b0f2d87e6c2c8e08a70fa38221c3f8e1e9d0b698f27c13466acd0ff288532a6bf0c770b6c89a7a86bf1f6d2f4f8da7cbcae0c773bcf9997cbcbe1e9d06748c6142b760bbb042d8796c3f361fc73d9e8590abcbf16650ed1831a419ba5399060c5997e3eda099329cf87a742c061665048182d7412ba4b65060c8216c3b760adb043d825ec2ef608a7052d878642da60cfb04c38211c2d8e67170f229279411d20cb130385de7e1802164705a38216c16b615bb06ad82064fac60c18a9cfc264c2fca0ce918c2856ec3b76085b052d858ec2ef608c70453833ec117a1de30b698568c16061e33302a9bd52bd3f1f6d04c987b642db20877063b8e8042b760bbb042d8796c2c8e08c7045387f1c5c021643048182c0c3d3a16d30bf29b1c2893f1f6d04c987ffcf2de1f1d0afe877f411fe45ef0b5f82cd4b23e098d062682134127e731f066c877641792369f0f975cc7ede026d810fc882f2418021f7d382c91f1c6d3e5e570f97821a4912e1740ac8fc7f648fae611ea48fd0024839a6f4525375847e127e0b4d378082f24f97a4d0d200494c64f83d661f8f6282d14118a56cead0fc7a4c932e62d70f6e827742dba4b0f3c785f07edb021f7d040c830645dfa532b23e382aa416d6176b0fb585dcc11e60af3058587aac1136168b0acd98fbc2cde0af93c479d734a62e59250ef78201415d2689705e758fbe18020ba9043482f3c2e8217e10474859442d221f2ea2f7c5e34a9de093f059a91bdc3fb20bc93b77828b497ee1ec505a282314c25d76ef84668a7f43efa5e0f057c833e42cde1def0f9897b741032358d057487e6c10b60bc729ee8790aa9df08b5237b975bcaede0ac504e28dee416161f0b0bb982bcc1a36099b0b759943cde8a0b12abb7d54b49e1240093c2782bcc2ed608c505d5859ac11e61db50acd911babadf1ea52429915bc80126f45047287c528adf09c52e7b5e5be929e1ec504e282be419f2586f045a831348fad7e6f8f98939bcb68a4aaea737c7bc41326164704a39413c10b61e5b0ad19f86294df08010f5294b6490a61f1505b5832842ee609810ed583304659a4b92a237de8d48a1e5784ac37d933c985e0bf53c9787f64db5e173f0ff7835bc3efa08cd0f9897b74ee8a3185060c87e6c7f5e0ae904348216c2f6246c50bed820a476e56daf8f788264cce5e17af057792abcb68a164704a38216c3cb617db0afd824ec154e2049170087cc42ee2504f0bd88568c3d1216d305829b622955f0c010f789a864886e25730add876ec1776085b052d8796c3f36163b0bbd8229c19f60bfb3d9e881243e6217710bd8821c43d1217410582821a4b179672f8fbe914bc3d5e5b2f84668f7d453fa25731db987894145220493066878ec2dd20ae92a97c296c180e308aa297c23349185792f8fff857fc1a7e1e6f05f7948bc8c5d612f859a97b3c9e117e2f8600820641832662f0574821a45001662fa04187db28c5f1f6d046687cc47bea3d7f2f6e9020aa45f1fff05ec85764196a17cf2aeb822ba985f1fff2fe7857fc3d7e0d3f0f3782fbc14e20b4d378095e5c7f5e6f3d29eb9fcb2bf9f4bcf0adf85cfc3fde0a710fbe82d343fb26f011fd79dd12979f1fd926e7830fc2f5e73d72bcb92244f3b96dcf85169fb3a9b9f1f7d356787ebc2dde6a19221b895cc2b76085b0fcd858ec409208cd3b3e5fb3e5dfa5ecf85b585dcc16160d8b2b67c5bc4f07665eb05f08a434e8556acf85a69bc04af2e7059040c9b65c4092093b0f2d8596cd40a72050f575933e131a178d0426832d43ffe574f0aff856fc2e7e1fef06b79bc043fb21f7d36c08d632ae9f794f2aa790d3c3efa7add31a787e4478de6f01362b58d3ef3ba1faea1a7c7ffc3d7e1e6f378095e5cdb027196aaa7c7ffc3fb215d92e2b5e53e3ffe0d3f0fec99a5a929f1fff325b9113c131a0c4d0bc6821343d7e15bf061f82f243f220cb51efa8a7f43fb231813cee9795c3db216d929e08273c432a74d30bdd88124669a2b84a227d90dc871d784fa00494c64de8a0b132e5e85c4aa09f0c010f788591c128e0b47042d8796c16b617db047d824ec1ab617710bd8821c43d121741043492c62871f1fff29bb9343c3d7e0c3f059a87db43fb21f7d0fc882f24f97a4009298c823347bea79dd0fd78bbf4a6560b6b0bb585dcc11e60b0b0f558226c2d16159b3c4794c5ceb9a16ef0b89895cc3dba3b73050e87894133a5a2d30665e23e100216f10f4987ffc16260d133ade87f0c137a085304ee85b743d5a7dcd386b824d43f0a78f10b909bd2a961f0d130be18214ce7b21ead06a2824d410a2422aa687d6fdc196a46f72f075943e14c6450fb88782872f21f1fff05899d6f4f46a09bcb887c7a4c10c65cbd042985ff4e8e15e0f85e490024a632552d278482bcc16d6176b05d5859ac2ee608f30eda82c2c1b1608ab0acd9e8d4195a0a1d2207972f4ab79440f8f498344c2e2608630ace82e7410a674710496833141a8a0cd53a159e3c2efef08cd14fe8f7d4c872659d23dc56fde145a0cb525fbc5bc43d261fff237b973dc801253192a9693c24932e0af305b585dac2cd61773047982c2c2f3608ab040d9dbdcb97a1d9d0be197edc143976f786898218c14c662f6a37bc226c3d36177304f982dac191637b9278458bde3d260853387b973de3b920ac51bdc82c2c3e161773057982dac1a36099b0b7593adae1ef0801200494c64aa5a4f0924cb8287415e6176b0ace82e743c16086b047985dd41156159b291e54dde10021e930fff857fc2b7e173f0fec87df4166a0bc9200494c64aa5a4f09057982dac2ed61e0b05d5821ac2cd61773047982c2c1136179b04558206c2b3673b705169265cd0ee5cbd04318298ccd6e0853050e828142fa6090505ce83354f87a1774b43bc5bc43d261fff0689876742f865e992fdbc214c2dba09dd05568fe84956e0ab3043a8280cabb2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfeff10d6d9c2dfdbe218639a8083bc431fff671082adca5ce0bb6e710c7ffdac420d0f06c7a2083ac431fff6510857fc192e159f053f823fc3bfe1ebf0f7b85d34179268e6e510fa08417925b672b8b93c5c3fb21eff041f876fc18be1df7059a82535a8420a152af1b308678de7add378092a5c972dd4218f9fb1085c843780d5210cf7d4b689c421a0e69544c947a7bb138899efd4c019e821be7385dfb50435b670bbf72086b6ce1df6c410c213c149e0d4f054785d3ce6fa42e6d010c204d14021f917b00a5f042cce0d0f06c782a3c196a47d7044787edc169acc00cbe0c7bc5e7820889051b82f24196a47d7041b87df43f2e0b4d177ebf604f301f3c18fec830043edacb410f6282714168a08c5057c833e4196a47d72686ac704194a0aa505f38787c3ebe095f05bb8597c19de0b4d053887df41b2a0a0704838216c12b6163b061d8cebb63830c010f78bdb0411c20ce10ff38339c3efa2efd7ec082d9c3ed20845040c8d6fc1ab1f6c1860087bc413269cc10be687f3410fe0d7f0b1f832fc19ee4e610637827bc169a0a71350c9f8bc4ae615bb04788216c16621f9b05c385d043fca0c8cce60f83046cfe15f704bb87ddc2dee1777053b859dcdb9e164d177ebf60418ee1f690422b1804fc5ee2810add821dc10b617e1244c82c442ca1e0c1860087bc41326449f0efc82fe43d3e1f9f068f85c7c3ede15af05a687df414e26a193f17895cc2b7608f1042d82cc43f3616fb0ba082ba41af1cb4185e4b6404196a47d73e5e934348012531956a08787c3ebe095f05bb8597ce7ae57fed6a0c7bc41326d64105e687f34122e087f06bf858fc197e0cf7273082d345dfa532b7ec082dac2ed61f6b059785dcc11e60af3058585b2c3d56089b0b0585a2c3f1615cb0acdae104b462779f3dbf98f24d97dd6418f788264d2f021df905fc85fe43dce1e9f0fcf8782416120b53068f825dc2e3e1f7d05a6900fc5dfa532b05b585dac3ed61773047982bcc161616cb0f558226c2c16168b0fc58572c2b36fd810b17aa1042b5eb841ef409cb64f3620cc55a806a1061802c6013bcf9b2fc2b761dbb0bdd8216c14b6095b0fcd825ec2df60c8705c38311c2c4e09870423830ec4c3a56b10ba065e077102b581177e94cac16d6176b0bb9823cc16160a4b0b6587aac1136160b0b4582d2c2b96161b0acdb7a05bb02fd818b6c85a446d05dd818b78b22042c321ed934e685f847cda72badac0d127c6cfe15f70fbb85bdc2eee164d177e94cac16d6176b0bb9823cc16160a4b0b6587aac1136160b0b4582d2c2b96161b0acdbea05bd0316f10fff9e23ceb9a53170b89830e43dba09bd0bce8957c977a08b905c4830c3f50316f1053bb1805c50208770f6c9a7342fc216510b4882a442c325f1cf140c2ea41a0a0c190add876ec10b60a5b0fcd85dec19f694810b1ca740418ee16d9194f6520618020ab90b5c832c419ea25470ba06e2068da672d964409127c2deee080e440c30043f020c170ff387e9ce7ae7f16f040d127c6cfe0c770afb87ddc10ee17770b2687a4c5dfa532b3cd882dac2ed61f6b0ba2833142ee608f3057982c2c2d960bcb0f558226c2d161f8b0ae58566d6a0208392d1882ea53a02167739de82874eb7a0c633ad8674063ed20be90add8216c3f367b3d23de6d4061002788f3ae698e5ca62e59250b89857042f3a15a8ec80c28b554020cb5268690024a63249970bb682dac2ed61773047982c2c3d561dab044d85e6c2d161fab19669ed74b43e0a1cfb00c7ffc192e0ab70527b98062b3ea60184ef92ffb8c030a0706838216c16b61f9b0b2387eece32daa01845a9247cde6d8a0184c683134109a0cb50fb68264d5802089d064e8234c19a61f17045bbb006893e16f6d600c2f25c801cc01860087db43e5208a90b2bb4004151de401860087db43ffea0010f94822a42cce165706878363c149e1fb705478223da0031fd90fbe8b3fc17d1a0018fff99ffc2fae1e1f0faf8277c16ee165f2bffc7df4878167ff8fff94ffc192e0ab70acf92ffe14fe449f0f7b54ffe83be1fd9060087bc41326757f05e685f343f9a0917069b835fc1aa6163f065f9cbfc2f7a31810b238791c168e085b052d82d6c3d0e17870f138356c4d7a17410ff290d62e5ff403f04da973fc168e200125f9573fee1fe085b0add9e3fc6d3e5e57365f82cbaf1ff1ed90b6c8573cd4820b2eb87fc30043f360b873dbf9795c3db215cf1116876ec14b60987135e97b42f6ff0c010f989a8143b7617bb052d8256c130e0c3b0b7a823c43cca7c0ababfd45fc8afe717f041b515fee2fe1fe7068f922442e7e62f4b8bfc7df4fcfd517f8b8f8a8f4146e796ebf3fc30043de21f6d223f857443ba215b7219585f6c3fb60c3b042d8296c12b60b870b238af3c2f76090712ce859942d2a361d040c511fe18021ef139ef992fc11c20ce106448265c3f0259bf1b4f9795c937e0b670f988591c3c8e0d47042d8296c12b617db0add823ec1af61f7b3b5882bc4183216390fe2831a4fb2e7f4b0fac566fe3db216d92808526fe6d3e5e5705b39fb043e620d19365f856ec3b760bbb0bdd8216c14b61e5b04ad85dec114e0cfb0b6387f1c18762e0131668dfbad97f1f6d060c8206418d24a80b25fc7bc41326449f0afc877e417f217f90fcf8782416120b53201f9e4fc3c4a0c4316799f4fcbcae61df0bed8216c12f616fb05c38311c2c4e563ebe9fdd64c3db216d90add940442c5e085b04bd8c11af27f583f291f8216c12f616fb05c38311c2c4e563f0f6c85b64a02256b10b17558fe3eda369f2f2b858bcad622f8704218360c89bd523f8add823ec158e0bc7060c9d64c6d3e5e570b1787cc4175262cd0f5c560fe2c8e3d03042d9de7c2b7675932f2b500feefbe1e2523dc9fee47d1e332cbbefcb3cc4b3a0a0704838216c12b61f9b061d9c82ae7bf0a2904da9977c893e2cf30fcf89674dd8a0a072f589b062cbbf09973ee287b6c13b6085b0f2d8591c3c0e259cb0efc7cc415e141df867b825dc3f4e1f972d788ad742bee) (ReplayFast.packedGroup 6 0xa600da68ec94516a2ad617e28a63443ffeb8d104ffba34371a3d0d14090ba34331a31fff6eb07a3463ffeb0d10aff82adc149ed160d868ebd45a1a30d0f06c78213c1a9e174f044787edce6fa177d056687f64e82daf51aa8b95c5c812e5b67258b87f643bee1fdf041f82edc2efe0c5f0fbeb388417ead1912d97997d416dd8b518fff8204c15f2b5510f148299c14ae1e0f058787a3c2f1e0c4f0f2785edc101e1f0f104687f648a5db5518fffa594562a2a2910ba187a5c136e094f0bcf82f7c12fe0aff04ff82cfc13eef25104b76c5463ffe0d250ef382f5c2e1e161f05af8337c3dbe1ddf052f835dde4a21daee728c7a4c3e8608c30576857b44a5996518fff85be42dce1ed704878287c3e3e0a9f04cf82e7c135e091f0f3bbc9463fb2d190d928fb1443ffefc51747085c3c3dbe8251adb387f7bf8a31fff0f148313cb6ce0b4ef628c7ffc15f20cf94c28ba3843c520a67052b8783c161e1e8f0bc78313c3c9ed3910bdb661463ffe0d250ef382f5c2e1e161f05af8337c3dbe1ddf06bb823bdc7221daeffc8c2fd49e1246f7333982dac2ed60af30bb9823cc3c160d0b0ee585f2c1756166b0ff58786c1616168b05a587ed43b6a17b751c882be419f2d39184078283dc7231fd94dd068e472d221e9354c8bca452b220a0506028214c928a0863060682c4cf21e09153d64656462de21e93059c85ce418621fc304f88214c2b620aad28c46a646101e16316f48a464537420a0ee8c8c7df48a5d91918b788798c18f209b1266682024125a388eef48c7a4d552208630f318214c141e1dd30b89832f4955d9691866c85f643bb20bf70bfb85f841632165106a283244a7b1aa918f498344c3ba64cccf948c7a4c3cc60d13043c87f0ceb15a291860087db43ffee8e1504887ca411520c670b338315c2cae0d0f06c78293c111ea021278491bdc16d61fd90fbe85dcc16160d8b67f087edc17d208cd2f6e87cc4181e0af92f07682463ffe9f11044b8325c196e0ab7730067c479e22096105d3be8439e231f6d04c987f6595c2bb11054e85d4c3ea616970adb9127c2bedbb118600bd4441a821da7045b820dd404246f70fbeae78415f20cf90fcb87d5c19aedd1104668c773ba2317db061d8216c12b616470bdd910dbea231f6d04c9a1444113a08d3066982c5dd8018511860087db58c220ca505528579c3c3e1f5f0b2fa80849e1246f70fbe82dac2ee60b0b06c5b3f84bc1ede11857c82ddc175e08cd06ca8281c120e085b04ad858ec1876204930ef71847182216177d08d00249a1aa021278491bdccce60b6b0bb582bcc2ee608f3068582c2c1b16159b5cf087b14168a08c5067c9943d1bc20a2d2b6763047efc20ae7068f9002540424f09237b87df416d6176b0bb9823cc16160d8b0acdb3f84bc1e08c5057c833e4ca1e09770ad787dbc119a1f31350c895cc11e20cad055897af39fc30a2d330f92fdbefc308010b78a1f857c420d6105b0b1384102d87e1a28b9ea24ed7aa6e142f087b14168a08c5067c85e9c9e1246f7333982dac2ed60af30bb9823cc1a160b0b06c58566cca1e6dcf46f0c2004195a79b13a1597af43e4216510548856c30bc399e1237bae786bc1e0a2d25fb66786100216f106b082d842ec216015f7087a4c195a0b6d05b585dcc3d56089b31de6fb86145ab8e10bb682dac2ed61773047987aac115617550fd2a13841439a6e1840085bc4893e0d6105b0858041a020a51360b8798395c308010b788234415a21ed10b6b8775c3c6e17370f5b87f5c3efacce1061b85e5c169acc20e670c2fd42f2e5b2f046b8798c195a0b6d14908583389c31fd973b0613862dba09dd0b1a6e386145a49973b4b85db3d1c308010b7887ffc142ac3610f80825841ac20b6105f885fc43b4e0c6705738579c2c2e0b17044b82a5c2d2e55170feca1684102ee7618bd38253546426d8137808f7d43cce5b450f6c9c164630a6a05307385944e40a176706b399c7411cdc3618fffb89855ac2b5616eb0c243c133e5b67042f6b58618021fff0f2093c5c192db5618fffb25841a1e0d8f04278293c1a9e174f39beb65862efa1fd93a0b833343f6dc9618fffbf9842bfe0ab768b0c567c14fe08ff0eff87bdd02c30ccd284b7f98782425b674090876ddbc42400920e691bdccce64f09214482bcc16d6176b05d5859ac2ee608f3058587aac11568a6104729ce9b14c308010b7887a4c195a08e5569078986100216f10fff8204d874208d1066882b442da21ed10af8877c4174e0c570b6b8775c3c6e1737065b85adc3d6e1fd95bd0830dc2f2e094d1efa96d1546426d8137809c164e72a08193cee8795c1552720506ab825a42eae0805046b87a1415f27792dbd0d0a248a2e7a8937a285e5d67420af9067c85d5c11ae9ba1bf3792abc3c4a1fc506129e024b689b3a1b48b85c4d2b425cbd1c2582db38743dda104878263c129e6436eed0c7ffd1b4209ff04cf831fc8fad8da1e55082fd52a42fea142d06568614c61ff5050e826943e2985a186568239416da0b6b0fb585dcc15e61dab063582bac16566f450f8a87a94134a1db53d1a82873fd4308010b7887a4c3d9a1dcd34429133416d6176b0bb9823cc16e608ab2e4a9776ca0a586a18b788346c2e361773057982c2c3ed6e120e550e52842e861e9704db85e7c17be097f057f826fc3fb209f704a68f7d4b68aeca1d1909b604de020819060c9e774c1ce5b1cca50c7db41326a8a1044e8234c19a61f17045b82a7c2f7eec00d450c5bc43d261f916e90a0c857c4216f90f7c827e42dce1ed70f8f82e7c163e1fd90f3b825347bea5b4551908233c3db217e175909544cde020c1905b982aa42ee60d4b058c7ac86e5b21ff3060585dcc15e60b73057582cadc6436f45246e68c86129aa421285a60c86d10a44cd27a982dabba4317d7050f85d7de781ad21afa9876d4181a0a0d0f90919cc130195218f4987d0c11860cc30576857b4137e0b350bc6832b416da0b6b0fb585dcc15e60c6b2bc2894b3c2430b6d33cc85db382435b6705bf60486b6ce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9898fec87df52311c989ff84a46243c52170f04c7a822323138189069282c3c2ebea088c0c4f7a24174e1f95478477a274d1208d1052b82f5c126ed689050a87e557621d689841baf2c4aa26a708d344fea242dae089f5d847ea27551216cd0f1ba4c23351316b53f189fc73551316f10f49b0225a11209cd0ae685a3cd10a0b6b0bb9831ac3f2ae8e1051f823dc119aa4894f988febc117e5b2f055887bbc3cc6160cd244c3004119a7add14fe9ce44c87253970ba07a226192a0a95058985c4c3fba0c5d386c74226100281090540a82263f2aa290e044c575c1abe9308ff84c200419021f95040085bc4110217f1514863c2612c20a670b738779c3c2e1717698469c27f612bb094a84820dbf61395090b9f6ec2726121e0f0b0f85a7c2f3eaa310409831cc3f2ad309fe18a8a4326131ef104c9a0424179a17cd0fe687a3c16be1fbf04bfaa08410260c735484ae4254a12163eca84d8374de8ae4b0d284d8374a41a6f452a89b92c372130a154fd8764262d6a2a6d06329a2735213098d0409831cc189a178d0426833dc2c7e4e61397f832fb0213080173f882c942e4a1f2504528237c2bbe09010b8085bb43bda82510639b88243efaba091aec835db74130d771a42a7fc43cbe5b2f3339823bc15e61e630656859ac1819e209852f835dc18e60c4d6604832f4b68a1f152296a12c43cbdcc098b7887e5568e29809296c9611497265b53051185dac1b12083104798582b30139ff10f2f999cc9e120af305b585dac19d6166b0bb9823cc13e61eab060d822ac2c56aff0cff8c25344bfa33f4d7f8d5e14ee265c9521ae9f2a410b2433d164279fc761e2098d7dd8b2fc5b7e26719641076fc7b1620c737e28a9085c7e1cbf18fbeb8fc5f8a2178d0bdba7cc4191de3f1f2f88204c18e6178d0626821355be20b3f334b99c635be3b5f1225e827dc2d6a53fedaf8deb74f2deeca104df797c6b6ce0bff64f887cfd90420b8d0fc6876fcf7ea600d31fa727c6142a1df73d6ea8bc543e2ce214178980eb43e30c010fb682fd48a5e29fd3b8b940f42e6273912f8b85d043f360c5b0b2d8febc10b60a5b0f2d82aec2b7615fb05e38301c154e0c19040c8c22c5c02161d069e8883cbb1a1e68d178c5ad4cafa6a16c178c7d142d8a15c50ee2829b47c9a525518538226c19361e9b0bb9823cc13e60a8b05c58322c100216f13a159ed842ca2452f04c082a449e960b6ed878f5ec5df62d5710fd9831cc3e8a16c50ae287715fc42fc512db392c5ca4aa30a71f2687df411360c9b054d87a6c2ee608f30579827cc16d60a6b05d58322cfea61df70f789791d18e2452f04668f7d416de29fd4f989c0aca07a1dbf0617834c4840a74d30f448592440e9d571ea38bf885f8a25b67258b87df43f2a41cd2686b388417ea552d278482bcc16d6176b05d5821ac2cd61773047982c2c3d560c1b0b45822ac10361df76938bf6042d5e452f04668f7d416de29fd281e82f441a6217312e1e8216c2b76081930738865419d2552f062d749c718e20a2d0400bf604195aec7120cd9176c3db24ddb04c07b1c6f1e2174506629f4eb18e31db504669cee368e31ec54498751c6100208134838824a41a520b290b9482e3c3c020b010f8793434a632ff910647859353e6217b6c838c7a4d3f620afd0b7e87bf413fabfb18676827b5e1619fb18fcaa7c43df6381210639b394415e61f0b0fb59f073af630a157d58beec5a762c8210639b2ac3f7631e93040e82bf42dfa1efd04fe833b413dafe210639bc2c3a7631f9546d887ecc10e60c730fa285b142b8a1dc57e2894954614e551327b8636c76b62fc517f306d6c6100216f10409a8a4412520d29059485ca43c020b01762894c649a1aff9106478253546426f011efa9b60417ee5b450f6c85f84fe5a70593073820642ca2080f390285fdcda3a0c9104028283c10121e85069693413f5631e93060e82e4d02420c730fcab8983956392b10bbb85edca41a5513398e64ac63d8a17770bdbaf2c4aa2660dd7c586f2c616e60cf30f7985dcc15e609f305b58346c15361eeb37a2ae2c3c96360dd29069937491b984b184a68f7d3f16364dd71906e2c6b42e1712ec58ea2c4b6ce0bff72106a2c6189a4891059f98bd3e1631f9505e4a5cc4131a178d062682bdc157e1e3f065abdcc53e631f7d1e378f7d4807e6f013dcb7dcc619b217d90eec9b9e32e631fd9057ba74c4157e094d065aa90850662cc210f1f9dc74aa267059519082dcc15521dcf0bb985f841a961f18c198c5b643db2172f2a108773b3a630bf54698878fc116a57ccc698c28543efaa931059aa1a850a621e632d97857bb0a631fff0589826f43fd60af30fb59ce6352630af92297829bb12631fff44e8826356c621e2906338315c121e0d0f0b878263c1b1e084f05278253c1a9efc310fec91c5b6c631fff6518b70c42df20ae70b6b8783c2c3e089f0acf85e7df862aa31adb38317b94631fff04b082e9c14ce16e70ef38785c192e1e97278bbf0c61026bc318bc6a2803b8631fff6218857fc196e0ab7063f829fc11fe1ef75218a05843bfda4318409a0b438863e5d1040982be419f2178d0626ac54567a2a7d1481885b342ebe1e7f4de8640c7efa29fd14de88585c3c6e1e8f0f8f825fd7c419fd18ba185a5c3d6e1e4f05cfa2803efa315e70eeb82c3c143e0bdf5f1069f4611a21da7052b87b5c126e09b75f1066f4707a20b170b9b85e3c153e17bf61686cf4611ee17b70bd385e5c3cee09f75f1060f47bba20a3f0fecad743bba31fd95ae887f5c3e1e091f0bf382cfcc99db5d18fbe9ab3cf5ba634ef2e8f0485f8a298d12a8ba0484b6ce1db70fef82edd9c420b8d586862746100216f10fffb3b44150216810af8877c418ae0cb70b5bbbb44b6ce1db6f768c204d5da30b35514873b463ffea2d10b668285c3c2e09370b478263c113e0d5f0baf85efc18fe1e7f6090823dc10260af9043787f65a3220a3f045aa368345a30cb55a6870b4615feec00c168c7ffc13fe0897064b82adc189e0a4f04cf8567c3dbe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x15d705eb85c3c183e161f06af82d7c11be0cdf0f6f8577c3bbe09010b80877b587920a5f055a82f25c411f1298fffa38a42df216e70f6b8243c3e3e0c9f054f8267c173eae2905e4bf7235c53b9c979648247b1c531fff7314827fc18fe1f7f51e4798a63d26fa496914833f43f260d170b8b82cdc3e6e1f8f0b4f833fd73920bc97dd8748a63d26c8290ba185e4c152e1e970b5b826dc129e179f057fb0f24167e09f77bc4831cdf0526399068d85dcc161637b97ee47e0a7ef12b9c9067c82be42fdee39104b7720a62de21e937bc4ae72547921ecd04e68285c3c2e1637049b8263c113e17bf0f3fb0f24147e08f753e4833e415f21eef71c8821bb4f931fd905e4bde2410260c7304b682dac3ed6f9890bb982bcc16e60b2b0b8d82ad4aa26e888d1e4c2f255f11c3c9dce482855e191fdc9fbc4831cc3f2ad988cee4fde24116e15b70feca5724106e0c4d3169a94232b93f7890639ae7243efa9a897e18a992373930c010fb687ffc1a4a0ca5055285a742bce0be70beb82c3c143e1e1f0baf87d7c15be16df04ef82f7c2fbe0bc97bc48204c18e6c6c90b2f831343f2a08b5514871b2775920b770466b6b23759399897bc476b27ef120813063987df48782178d70a47cb262de2f0c90ff882b5c183e1d9f05e4bde259992098d0bc6879dc163e1fd94f98733263cee08cd0fdabde2418e61fd90fbea7cc5491277f72d9782c7c7f5e0d350bb782ac43cc60cad2f5e7c327be92c0c9040e8345c166e1fd96aa4703262f6e17a70bcbafd263fb2a948efa4c23343fb2f749040e8345c166ed548fba4c2f25ce920a170b3fa8523ce93080171a4bcd2411020c81054bbde243efa9f3151788205c2f1aa648f9a4ea5256b12208d069a9dfdbc6930801054085a042d6e17970466bde259a92178d4f98830db9a93f7890409831cd0292aed0eaa4c7a4def120c7354a487fb415fa16fd0f7e827f43f26169f5fd86a527e292161f06afb5923e293f649044f859fc1792a148f0a4c7cd5d311a149847b82335fc9181498fbea6a23fc931f7d7bc48204c18e60cb5534485e353e6208befb24e59242f3ed64985e4a96232c931f9505e4a01234c93f7890409831cd5da1fa498f788264c2d9a0bcd0fe6820b415a61617048b878dc1a6e1e8f06c787c7c16be1f5f0fdf821fc12fe0d7f052982f2419ee1fd97bc48204c18e69f89050a82335b0920d350b5aaf0c53e21d849fbc48204d00920c6568248216c2c8e31816c8474127ef120813058387a1c184e409cc024fde2410260c737e18abb433f13163f045aa4c235f13f7890409831cdcb11f789c6c487ffd571215ff064b82adc149e159f053f823fc3bfe1ef705e4a05835713fd89042f85ffc16fe1db70f7f820fc176e174f05cb82f258b11fd8986b9b3624f9ce0d0f04278353db2c1cd8986c7ba0831b130c6705e49545b6b130a67052b82c3d2611e5898f9aa82234b130cb54984716263e6a1fd95d847e626197a0ab564c476626116ae8e0ccc4c7df5bc21) (ReplayFast.packedGroup 4 0x7ffdef12ff290626a52a5a8d216f90b7387b5c121e0a9f04cf82e7d5c51d4698fffae2a530d209ff044b832dc3dbe0c7f0fbfa592330d3ada96834ac1a4174e1de70f4bae6a360d39fa95034741a62dae161f0bcfae6a340d3cfa96bd48319c18ae170f04a7b8aa33f5317430f5b8777d5d51cfa9858b85cdc19be0aff715475ea7ef12b9c97f94831352952a3a955d4abaa417ae0d776fa48297b5753f7895ce4bfca4189a94a904db827ddbe920b3ed1d4fde257392ff290626a52a411a217976fa487f5b5b53f7895ce4bfca4189a94a9067e85c5c3e6e1f8f0b4f833fde5921e3edcd4c30043de2f7890639ae725fe520c4d4a54abaa43c82096106448785c3e2e09970fd387f9c3fb21f7d4d44bf0c35d53f7895ce4bfca4189a94a95d5482b9c13ae0d0f0f4f87e7d7e920d1edd54fde257392ff290626a52a5c5521da7063382c5c2d2ef2c90bf378aa78552098f4b2470aa779529ca90f3fa5923795394a905e4a92a3395396497bc4ae725fe520c4d4a5485efde5920a3eca54c7ffdf4920a7ed254c7ffc126e0ab74ee487e5b71531fff7bc4ae725fe520c4d0f148299c14ae1e0f0f4785e3c189e1e4f0bdbb7d243e1dff29840087ffda6521e810f148219c14ce0a570b078783c2d1e1e8f05c785e3c189e164f0f27b0f243e1ef7890409831cd73921fd905e4822d5a111d329840087ffdef12b9c9789482c942e4a1f2504528279c3bce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b12 : f 12 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = false) (b84 : f 84 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 40, 65, 77, 79, 97, 99, 136, 169, 184, 193, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 49 ||| pos 68 ||| neg 84 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 136 ||| 2 ^ 169 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h40, h65, h77, h79, h97, h99, h136, h169, h184, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R3.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b38 b39 b48 b49 b68 b84 b92 b96 b103 b106


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R2.H2 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R1.H2 := by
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
  have result := Packed32Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L3Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed32Bank.L4Data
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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L4Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof)
