import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(0,true,false),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0


namespace Packed313Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,true),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R1


namespace Packed313Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,false,true),(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,false,false),(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R2


namespace Packed313Bank.R3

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,true),(60,false,true),(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,false),(60,false,true),(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R3


namespace Packed313Bank.R4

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(26,true,true),(35,false,false),(60,false,true),(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(26,true,false),(35,false,false),(60,false,true),(7,true,false),(0,true,true),(41,true,true),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R3.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R4

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17) (leaf 131951596797976)) (.fork (leaf 123709622509721) (.fork (leaf 120900256599719085723467912) (leaf 4538769)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4555249) (leaf 955748349207967563039883952259))) (.fork (leaf 84122371432583) (.fork (leaf 130) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1368103) (leaf 89462576903014139050622984))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1351717) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 123157382692916) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 84628054252200188107194376) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 29138736029701)) (.fork (leaf 35736342749209) (.fork (leaf 638797008801739530532833755139) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 15033172059) (.fork (leaf 15033172027) (leaf 97))) (.fork (leaf 26) (.fork (leaf 4342019) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4366867) (leaf 4301323))) (.fork (leaf 4235779) (.fork (leaf 4358499) (leaf 4276579)))) (.fork (.fork (leaf 4211043) (.fork (leaf 17044108140551) (leaf 84628054252200188107210760))) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 66527500738601)) (.fork (leaf 66527500754985) (.fork (leaf 98) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 69827109511271) (leaf 70927023825015))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 68727597867093) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 70927023808577) (leaf 4292987))) (.fork (leaf 4227449) (.fork (leaf 4276483) (leaf 4210947)))) (.fork (.fork (leaf 122) (.fork (leaf 1193447346517305449837751713954) (leaf 130307497681061))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 131407143526567) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 123157516910646) (leaf 56627600613383))) (.fork (leaf 24741763391493) (.fork (leaf 89464347826477860678565896) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 35737416605737) (leaf 4309289))) (.fork (leaf 4334095) (.fork (leaf 4325657) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 69827109511223) (leaf 68727597867109))) (.fork (leaf 66528440279095) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4424081) (leaf 4432411))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4489723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224686273)) (.fork (leaf 141304358904001) (.fork (leaf 15034179680) (leaf 15033917536)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 131956428636256) (leaf 15772418144))) (.fork (leaf 16108052592) (.fork (leaf 16107921520) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 141303419248833) (leaf 141304224555201))) (.fork (leaf 141304358772929) (.fork (leaf 113) (leaf 123154966773776)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424177) (leaf 132506789404873))) (.fork (leaf 132506789388489) (.fork (leaf 129363770408741611181998220) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 132507192107241)) (.fork (leaf 131407277777123) (.fork (leaf 140203907735783) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 149916247450677025093320880) (leaf 123156845821996))) (.fork (leaf 1941613) (.fork (leaf 90673421238059478307602444) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4268551) (leaf 4260137))) (.fork (leaf 29140078370853) (.fork (leaf 35738221977645) (leaf 4440493)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4456849) (leaf 120900256599719085723451528))) (.fork (leaf 66528305913909) (.fork (leaf 68726792233005) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 110511187435657)) (.fork (leaf 4538755) (.fork (leaf 4555235) (leaf 4407779)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 130307497681093) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 4489617) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 125132013540254747425161358) (leaf 123710025162911))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 139103322218709) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 145080544100152117189804192) (leaf 145080544100153216701431968))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 4555259) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4424085) (leaf 4538779))) (.fork (leaf 4407707) (.fork (leaf 4522465) (leaf 4530727)))) (.fork (.fork (leaf 4506001) (.fork (leaf 122606218076311) (leaf 131951059927056))) (.fork (leaf 16308633616) (.fork (leaf 139105067180253) (leaf 4473315))))) (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 4489627) (leaf 118210990497927))) (.fork (leaf 4489697) (.fork (leaf 123709622395033) (leaf 127008023060679)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 140202699579551) (leaf 119311441666201))) (.fork (leaf 118207768879239) (.fork (leaf 118208171548823) (leaf 12953575609))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 123318403422882320981606536)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 140200686117023) (leaf 139105067180221)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 140204578824415) (leaf 122608365592731))) (.fork (leaf 139101174472885) (.fork (leaf 149916247450678124873384112) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 128108608643271) (leaf 118211393151111))) (.fork (leaf 127550160291368085293949090) (.fork (leaf 106115691307167) (leaf 106115691372703)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 123317222723171364021371016) (leaf 4522433))) (.fork (leaf 4440469) (.fork (leaf 4407791) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 10671595675)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 127004935774343) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 132506789404841) (leaf 4473257))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 123709622493337) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 4440541) (leaf 105014032031895))) (.fork (leaf 1679437) (.fork (leaf 121506572230805) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 1105927) (leaf 132505178546321))) (.fork (leaf 106113677861009) (.fork (leaf 123155503644696) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 35737416622121)) (.fork (leaf 132507192058031) (.fork (leaf 55528894308389) (leaf 1876069)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 64328209031237) (leaf 93091568025198314593222676))) (.fork (leaf 42333143932933) (.fork (leaf 93089501971846011145191444) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4210995) (leaf 4260121))) (.fork (leaf 4362575921) (.fork (leaf 4362477601) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 4260217) (leaf 66528306044981))) (.fork (leaf 8657575985) (.fork (leaf 4243717) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 64328208916533) (leaf 21442020302851))) (.fork (leaf 1302559) (.fork (leaf 106113677910161) (leaf 110510650499207)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 56628003282983) (leaf 4210971))) (.fork (leaf 30238650343447) (.fork (leaf 84626873552489231146975240) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 2105473) (leaf 4456945))) (.fork (leaf 4424109) (.fork (leaf 469803011) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 1286173) (leaf 35737953542185))) (.fork (leaf 1777753) (.fork (leaf 123156577386536) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 135805726941411)) (.fork (leaf 140204578889967) (.fork (leaf 148707174039094307952623788) (leaf 134706081079523)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 140203907735759) (leaf 132507192058063))) (.fork (leaf 66524816023577) (.fork (leaf 4473267) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4424173) (leaf 4424137))) (.fork (leaf 4424117) (.fork (leaf 4424105) (leaf 4440475)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953559201) (leaf 12953575585))) (.fork (leaf 1318945) (.fork (leaf 66524816023593) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 131781917195878797998850196) (leaf 106115288719541))) (.fork (leaf 125909316706469) (.fork (leaf 134705544192197) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 4227381) (.fork (leaf 46732801155093) (leaf 119311441764553))) (.fork (leaf 86322065875085) (.fork (leaf 137826103662177163849269384) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4440501) (leaf 4440461))) (.fork (leaf 4407731) (.fork (leaf 4489713) (leaf 12953559225)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 140200686117047) (leaf 153543024963568506460930236))) (.fork (leaf 4440573) (.fork (leaf 121506572230797) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 15033172035)) (.fork (leaf 15033172003) (.fork (leaf 15033171987) (leaf 15033171979)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 4227373) (leaf 103914386186381))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 4522419) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 15771959336) (leaf 138004616012003))) (.fork (leaf 123708011454609) (.fork (leaf 15771762704) (leaf 1925267)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 110512261177481) (leaf 12550537232))) (.fork (leaf 1532067) (.fork (leaf 1532051) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 113643749955258445950812216) (leaf 4358523))) (.fork (leaf 4342043) (.fork (leaf 102762974726248130400518164) (leaf 51132995575837)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 85837127663781805736230924) (leaf 4292893))) (.fork (leaf 4276565) (.fork (leaf 4227413) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 102762974708232082422267924) (leaf 42334217805837))) (.fork (leaf 4342101) (.fork (leaf 4211027) (leaf 4358453)))) (.fork (.fork (leaf 4276533) (.fork (leaf 29140078338053) (leaf 30238247673863))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 57731273482279) (leaf 8657575999)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 65427989127267)) (.fork (leaf 57731139264549) (.fork (leaf 4358521) (leaf 4309353)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4342041) (leaf 84628054252200188107210772))) (.fork (leaf 8657575969) (.fork (leaf 4227433) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 79791760605864921497911300) (leaf 4227337))) (.fork (leaf 4424077) (.fork (leaf 129363770408741611182047396) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 4440509) (leaf 4407723))) (.fork (leaf 4456905) (.fork (leaf 118208171532423) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 15033720928)) (.fork (leaf 15033589856) (.fork (leaf 15033327712) (leaf 15033262176)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 10939924496) (leaf 124805778268291))) (.fork (leaf 124805644050563) (.fork (leaf 123709622509781) (leaf 4424157))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 4456929) (leaf 9866182672))) (.fork (leaf 110512261111943) (.fork (leaf 123708011454621) (leaf 123708011454623)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 123709622493385) (leaf 123709890928797))) (.fork (leaf 138003676356763) (.fork (leaf 138003542139035) (leaf 14698020880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 132506789159081)) (.fork (leaf 1384489) (.fork (leaf 1646665) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66526426767385) (leaf 40133852209157))) (.fork (leaf 40133852209159) (.fork (leaf 40134926082057) (leaf 1122313))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15033983072) (leaf 9663963152))) (.fork (leaf 1204259) (.fork (leaf 1138723) (leaf 1204235)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 1138699) (leaf 9664618512))) (.fork (leaf 1204339) (.fork (leaf 1138803) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 94567664025616) (leaf 48930482233365))) (.fork (leaf 48930482233367) (.fork (leaf 48930482233353) (leaf 110511187370119)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 64328209031205) (leaf 66526426865689))) (.fork (leaf 122609976533143) (.fork (leaf 90671650296583557193433100) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 4292907) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 106115288703129) (leaf 106115288719513)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 15944596496389))) (.fork (leaf 4243741) (.fork (leaf 35738221912093) (leaf 91818415939715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 131781917195880447467733156)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4292929) (leaf 35738356146207)))) (.fork (.fork (leaf 4276521) (.fork (leaf 90673421238057828838834188) (leaf 4210987))) (.fork (leaf 55528088969221) (.fork (leaf 25841275035655) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 4227393) (leaf 95667175669776))) (.fork (leaf 1417261) (.fork (leaf 9664815120) (leaf 9664552976)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 9664159760) (leaf 9663832080))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 4227365) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 88859811120685952352403462) (leaf 4210983))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 4456897) (leaf 106115691372719)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 106115557138605))) (.fork (leaf 11543928876) (.fork (leaf 20342374440963) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 4362575905) (.fork (leaf 4276531) (leaf 93091568007182266614972436))) (.fork (leaf 66528306077785) (.fork (leaf 48929945346069) (leaf 4325683)))) (.fork (.fork (leaf 4309347) (.fork (leaf 35738356211743) (leaf 66528440295513))) (.fork (leaf 4260151) (.fork (leaf 4243811) (leaf 126945623585573977877397636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 12953575613)) (.fork (leaf 140204578889951) (.fork (leaf 132386453901671256282251414) (leaf 4489665)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407735) (leaf 4456857))) (.fork (leaf 11275493416) (.fork (leaf 85222151577731) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 139105067245789) (leaf 14698111123))) (.fork (leaf 12550627475) (.fork (leaf 98416693764227) (leaf 85222285795459)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 100615582834823) (leaf 4424129))) (.fork (leaf 12550848566) (.fork (leaf 138001528610971) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 142057860575698924233867414) (leaf 151729562424653919393988790))) (.fork (leaf 109412615250051) (.fork (leaf 129968307114532419996565646) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 121510330785941) (leaf 123710025162959))) (.fork (leaf 4407799) (.fork (leaf 4407767) (leaf 4407727))))) (.fork (.fork (.fork (leaf 17114816699) (.fork (leaf 16980598971) (leaf 1990843))) (.fork (leaf 1925307) (.fork (leaf 138001260044443) (leaf 138004750229731)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 117110136316053) (leaf 12550643867))) (.fork (leaf 12550832180) (.fork (leaf 15772057652) (leaf 14698315828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 12550733864)) (.fork (leaf 109411541508227) (.fork (leaf 121510330671253) (leaf 2039929)))) (.fork (.fork (leaf 1499191) (.fork (leaf 10201751576) (leaf 1204331))) (.fork (leaf 1204315) (.fork (leaf 1204283) (leaf 1204243))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 9664225296) (leaf 1204291))) (.fork (leaf 1138755) (.fork (leaf 132506252353737) (leaf 13087408144)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 16107266160))) (.fork (leaf 132504104607889) (.fork (leaf 132506252353681) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 14698111115)) (.fork (leaf 12550627467) (.fork (leaf 13087367299) (leaf 10939883651)))) (.fork (.fork (leaf 1990667) (.fork (leaf 16107044875) (leaf 1925131))) (.fork (leaf 1794059) (.fork (leaf 1597451) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 4496384003) (leaf 2348900355))) (.fork (leaf 1990875) (.fork (leaf 1925339) (leaf 1794243)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 4243797) (leaf 68725718556749))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 67627952005219) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 47830433718279) (.fork (leaf 113039213249465437307715638) (leaf 4260215)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 4243715) (leaf 4260135))) (.fork (leaf 1908841) (.fork (leaf 137825513366366805143617672) (leaf 1990851))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 16107724912) (leaf 1925315))) (.fork (leaf 1597547) (.fork (leaf 1597531) (leaf 1597627)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1597475) (leaf 1597587))) (.fork (leaf 1597459) (.fork (leaf 124807926014083) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 91277957880799342247591950) (leaf 44535523139599))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 100344827939107644646129676) (leaf 1613893)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 132386453901670706190794902) (leaf 12550783022))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 141453323878914215296663700) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 132990990575935767857922200) (leaf 127550160291364786691915910))) (.fork (leaf 121510330785989) (.fork (leaf 122712686017380005652349062) (leaf 13825957966)))) (.fork (.fork (leaf 1810525) (.fork (leaf 4456919) (leaf 4456879))) (.fork (leaf 4456871) (.fork (leaf 4456855) (leaf 4424149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4440451)) (.fork (leaf 4260143) (.fork (leaf 4227405) (leaf 135804653068487)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 4424185) (leaf 134705007206611))) (.fork (leaf 136902151184567) (.fork (leaf 1433647) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 35738356211759) (leaf 12550766636))) (.fork (leaf 136902151184565) (.fork (leaf 2089087) (leaf 68725718491165)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 132507191861423) (leaf 4210975))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 4227333) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 61028331806795) (.fork (leaf 80999653353768227677749252) (leaf 4227341))) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 4260127)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 43433863667727) (leaf 1531995))) (.fork (leaf 1531963) (.fork (leaf 1826911) (leaf 1957999))))) (.fork (.fork (.fork (leaf 12550660251) (.fork (leaf 1532019) (leaf 1532011))) (.fork (leaf 1531971) (.fork (leaf 1531939) (leaf 1531923)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 12080930868) (leaf 129968307114532419996565670))) (.fork (leaf 11678277678) (.fork (leaf 30239992635415) (leaf 4292909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 122109330011296305306026116)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 90673421184014633310388236) (leaf 12215148598)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 4440477) (leaf 4407763))) (.fork (leaf 4407703) (.fork (leaf 17114833147) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 151125025727869210456785108) (leaf 136905372803273))) (.fork (leaf 4424181) (.fork (leaf 122109329903209914249134212) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 4440565) (leaf 132386453901671256282251430))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 140204578824383) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 11544059948) (leaf 128106595147913))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 139101174472877) (leaf 118209782210711)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 140200686117039) (leaf 140204310192311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 4407807) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 92487031319405306755432466) (leaf 136905775456441))) (.fork (leaf 2023543) (.fork (leaf 69826438094895) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 2072701) (leaf 69823350956079))) (.fork (leaf 139104664330421) (.fork (leaf 1548349) (leaf 2007157))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 69823350956087)) (.fork (leaf 117110136348821) (.fork (leaf 138430640403998419151503498) (leaf 4555201)))) (.fork (.fork (leaf 4473273) (.fork (leaf 4407759) (leaf 4407755))) (.fork (leaf 4538849) (.fork (leaf 16107462768) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 10939850883) (leaf 1990819))) (.fork (leaf 1335411) (.fork (leaf 1925283) (leaf 1335403)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1335363) (leaf 1335355))) (.fork (leaf 1335443) (.fork (leaf 1335315) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1335331)) (.fork (leaf 1990803) (.fork (leaf 16107331696) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 17248559281) (leaf 1990763))) (.fork (leaf 1990747) (.fork (leaf 1990723) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1990771) (leaf 16107044883))) (.fork (leaf 1925139) (.fork (leaf 16107044971) (leaf 16107044955)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107069552) (leaf 16107044923))) (.fork (leaf 1925179) (.fork (leaf 131952938975276) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 1794163)) (.fork (leaf 1925187) (.fork (leaf 16308928564) (leaf 16308944950)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 16308879406) (leaf 132386453874649108426571926))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 16309346531) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 1925227) (leaf 1925211))) (.fork (leaf 131953475846196) (.fork (leaf 131953073193006) (leaf 1450033)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 106114751783057) (leaf 65424633159703))) (.fork (leaf 1990691) (.fork (leaf 16107044899) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 1253401) (leaf 15772442819))) (.fork (leaf 16309379299) (.fork (leaf 92368640737296) (leaf 123708011454617)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 10201686040) (leaf 13087473688))) (.fork (leaf 12550602776) (.fork (leaf 14698086424) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 10939990040) (leaf 11275624488))) (.fork (leaf 138005018599635) (.fork (leaf 16309313699) (leaf 16309313731)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 92369177608216) (leaf 142056975131983386175389846))) (.fork (leaf 13087604776) (.fork (leaf 124808731320451) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 118211661586583)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 59930162339885) (leaf 4227429)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 89464347826477860678582308) (leaf 4440533))) (.fork (leaf 1515577) (.fork (leaf 11275427880) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 13087563907) (leaf 14698217512))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 1597579)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 1335435) (leaf 13087432835))) (.fork (leaf 12953526449) (.fork (leaf 132504104607913) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 140204310323415)) (.fork (leaf 140202699579599) (.fork (leaf 123159127523406) (leaf 43435608825863)))) (.fork (.fork (leaf 4227401) (.fork (leaf 40134925950983) (leaf 40134925950981))) (.fork (leaf 57731139051561) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 99135754527527676485861384) (leaf 4309321))) (.fork (leaf 55530505183301) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4243789) (leaf 4342089))) (.fork (leaf 4260169) (.fork (leaf 42336097181701) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 46734412161093)) (.fork (leaf 44535523156041) (.fork (leaf 123158724870216) (leaf 94568200896536)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 100344827939109294114947140) (leaf 100949364644900102929465414))) (.fork (leaf 4211023) (.fork (leaf 13825065027) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4260111) (leaf 4210959))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 100949364644900102929432590) (leaf 1630279)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 4260175) (leaf 122609976598687))) (.fork (leaf 66527500509225) (.fork (leaf 29139004465157) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54430590853123) (leaf 54430456635395))) (.fork (leaf 134705812644067) (.fork (leaf 64324987412517) (leaf 4362592305)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 4227437) (leaf 4227357))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 4211047) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 66526426865737) (leaf 4489643))) (.fork (leaf 4456863) (.fork (leaf 4424189) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 113259361976336) (leaf 109960827043856))) (.fork (leaf 13422362659) (.fork (leaf 11274616867) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 54428443107331)) (.fork (leaf 54428308889603) (.fork (leaf 113260972589096) (leaf 47834058006599)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 4276563) (leaf 109962437656616))) (.fork (leaf 11275034664) (.fork (leaf 11274616851) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 13422977096) (leaf 136617030250594996665729156))) (.fork (leaf 16980599027) (.fork (leaf 138005152948451) (leaf 101715094446217)))) (.fork (.fork (leaf 101715094462601) (.fork (leaf 119309428007063) (leaf 151125025727869210456785076))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 116008879808643) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 66528440148023)) (.fork (leaf 16309092424) (.fork (leaf 113261241024556) (leaf 11543863340)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 131955220676686) (leaf 13825171534))) (.fork (leaf 13825302606) (.fork (leaf 13825065019) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 100949364581849158054887438) (leaf 21441483431939))) (.fork (leaf 67627146567755) (.fork (leaf 67627415068771) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 52228882915351) (leaf 17044242358287))) (.fork (leaf 745539) (.fork (leaf 548923) (leaf 56631493189671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 13825064979)) (.fork (leaf 876563) (.fork (leaf 14844950634499) (leaf 14844816416771)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 2348965891) (leaf 65426781003847))) (.fork (leaf 18144022454295) (.fork (leaf 1564735) (leaf 4424093))))) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 4243813) (leaf 1761367))) (.fork (leaf 119307280490633) (.fork (leaf 130303739125901) (leaf 4424125)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 139639713752531290929283214) (leaf 136905372803303))) (.fork (leaf 136905372803301) (.fork (leaf 4489675) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 129968307051481475121987726) (leaf 25840603750407))) (.fork (leaf 43433863536647) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 1712209) (.fork (leaf 88255274414891845003001860) (leaf 12645390409731))) (.fork (leaf 13825368142) (.fork (leaf 12080078900) (leaf 1138747))))) (.fork (.fork (.fork (leaf 55528357404677) (.fork (leaf 1138779) (leaf 67626072629275))) (.fork (leaf 67626206978075) (.fork (leaf 13826023502) (leaf 15772270670)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 16309141582) (leaf 13825564750))) (.fork (leaf 4309253) (.fork (leaf 4325685) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 942139)) (.fork (leaf 67627280851043) (.fork (leaf 10201030680) (leaf 11543207980)))) (.fork (.fork (leaf 483347) (.fork (leaf 67623924883483) (leaf 67624059232283))) (.fork (leaf 876603) (.fork (leaf 8255266907) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 10201292824) (leaf 745491))) (.fork (leaf 942171) (.fork (leaf 8657575997) (leaf 65427854876743)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 67627683438675) (.fork (leaf 7718363235) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (.fork (leaf 3959660571) (leaf 68727732084829))) (.fork (leaf 70926889607261) (.fork (leaf 64328745918563) (leaf 11275165736)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 94569274638376) (leaf 11543666732))) (.fork (leaf 8255332411) (.fork (leaf 8255332443) (leaf 942099))))) (.fork (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644179) (leaf 44535388872717))) (.fork (leaf 59928820162629) (.fork (leaf 98531217821735768159698950) (leaf 4211015)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 2348867587) (leaf 483363))) (.fork (leaf 54428711542787) (.fork (leaf 64327672045589) (leaf 99740291233317385788735498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 56630687899719)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 39034206347267) (leaf 1794155)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 4260167) (leaf 876635))) (.fork (leaf 8255135803) (.fork (leaf 7718330403) (leaf 1695823))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 11543470124) (leaf 11543601196))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 68723839311917) (leaf 4227453)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 11545744547843) (leaf 110621361578709332567834670))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 4211055) (leaf 8523833435)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (.fork (leaf 67626341195803) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 99517413531813) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4456895) (.fork (leaf 91277957943849737030778894) (leaf 91882494582086001678942224))) (.fork (leaf 34636696870935) (.fork (leaf 4227377) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 12080021515) (leaf 12080021523))) (.fork (leaf 12080341044) (.fork (leaf 12080472116) (leaf 738238467)))) (.fork (.fork (leaf 876555) (.fork (leaf 23641312026627) (leaf 14844279480323))) (.fork (leaf 57729796874309) (.fork (leaf 33537051025429) (leaf 139104664461493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 118482109776551452418818180)) (.fork (leaf 4424073) (.fork (leaf 139639123456720932223631502) (leaf 4440547)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4522491) (leaf 4440571))) (.fork (leaf 4506027) (.fork (leaf 4456959) (leaf 4522395))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 18143619768341) (leaf 10200834072))) (.fork (leaf 1794107) (.fork (leaf 1794139) (leaf 3959676955)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 139639713815582235803861134) (leaf 127008023109831))) (.fork (leaf 140202833862863) (.fork (leaf 10671579283) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 4473225)) (.fork (leaf 4407743) (.fork (leaf 125906229469349) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 136616439954784637960077444) (.fork (leaf 4440549) (leaf 11543085091))) (.fork (leaf 286739) (.fork (leaf 286731) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 738254851) (leaf 6107127819))) (.fork (leaf 4243821) (.fork (leaf 13825064971) (leaf 13422362635)))) (.fork (.fork (leaf 942091) (.fork (leaf 3959644171) (leaf 41233498071043))) (.fork (leaf 1275158531) (.fork (leaf 10201489432) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 1138795)) (.fork (leaf 8255266875) (.fork (leaf 11677884462) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 4260207) (.fork (leaf 57729796874249) (leaf 142057860602720521998090390))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 137221566956385805480247430) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 8523833459) (leaf 14698528846))) (.fork (leaf 1532043) (.fork (leaf 4407751) (leaf 9329238147)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 4211039) (leaf 65428391780451))) (.fork (leaf 68727732084845) (.fork (leaf 136904835801273) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 113261777895476) (leaf 4506031))) (.fork (leaf 4473335) (.fork (leaf 4473303) (leaf 4473271)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4440499) (leaf 4522399))) (.fork (leaf 4489631) (.fork (leaf 128105521160329) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 4506063) (leaf 4440523))) (.fork (leaf 103915460059277) (.fork (leaf 118482109776551452888604804) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 152334099125940578825339064) (leaf 149311710749391465442230446))) (.fork (leaf 4243837) (.fork (leaf 68723839311925) (leaf 68726792429645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 68727732019293)) (.fork (leaf 113259898847256) (.fork (leaf 79187223900077411688054791) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4473321) (leaf 47832447000599))) (.fork (leaf 17248559289) (.fork (leaf 127550160291368085226799238) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 130304812884133) (leaf 127005875314855))) (.fork (leaf 100616656707719) (.fork (leaf 130304812884139) (leaf 12953575601)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 145080544100153216969932960) (leaf 35737953558569))) (.fork (leaf 135805190037703) (.fork (leaf 66524816023607) (leaf 147498100659037338362216648)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 55528894341157) (leaf 91819355463811))) (.fork (leaf 96218610196615) (.fork (leaf 103914386186389) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 4456873) (.fork (leaf 126945623585576176900653188) (leaf 87421443301511))) (.fork (leaf 103915460010125) (.fork (leaf 66524816023605) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 14698143899) (leaf 148706731317236538923385004))) (.fork (leaf 130303739076749) (.fork (leaf 4456839) (leaf 141302345441489)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 136905641238745) (leaf 136904835915945))) (.fork (leaf 141303956119745) (.fork (leaf 45631544647683) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 118209782145159)) (.fork (leaf 95119232770189) (.fork (leaf 140204578889919) (leaf 134702322573477)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 132507192074449) (leaf 128759233702948603344208010))) (.fork (leaf 14698127515) (.fork (leaf 4456951) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 128104447402149) (.fork (leaf 15504023779) (leaf 4473299))) (.fork (leaf 136904835899561) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4522489) (leaf 4473337))) (.fork (leaf 4456953) (.fork (leaf 134705544192165) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 136905641205973) (leaf 140204444672231))) (.fork (leaf 139105067245757) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 134705007206549) (leaf 4538777))) (.fork (leaf 4555257) (.fork (leaf 20341837570051) (leaf 4522393))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 95669054717996) (leaf 4362592317))) (.fork (leaf 95668786282536) (.fork (leaf 4362592289) (leaf 4243725)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 81605370651179753903570950) (leaf 44535120453701))) (.fork (leaf 8389615707) (.fork (leaf 136904298930391) (leaf 8255332459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 136902151184553)) (.fork (leaf 92919001325703) (.fork (leaf 16980599019) (leaf 109962840309806)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 98966247473176) (leaf 109961363914776))) (.fork (leaf 1744981) (.fork (leaf 13422649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422362683) (leaf 10200743955))) (.fork (leaf 10201423896) (.fork (leaf 61029808365607) (leaf 8523833403)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 6107389979) (leaf 13422911560))) (.fork (leaf 10201096216) (.fork (leaf 548883) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 11677319179)) (.fork (leaf 48933972287513) (.fork (leaf 14698479688) (leaf 1794083)))) (.fork (.fork (leaf 1794067) (.fork (leaf 13423370312) (leaf 13423108168))) (.fork (leaf 66526426882073) (.fork (leaf 141453323896930263274913940) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 11274838056) (leaf 6778806339))) (.fork (leaf 4496334851) (.fork (leaf 942147) (leaf 876611)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 4358437) (leaf 48934106505241))) (.fork (leaf 1275125763) (.fork (leaf 1275109379) (leaf 65426780905495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 39033669476355)) (.fork (leaf 11677425710) (.fork (leaf 67623924949019) (leaf 67624193450011)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 9866141827) (leaf 16846250171))) (.fork (leaf 16846250203) (.fork (leaf 59928551661581) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 66526426882121) (leaf 99516339658901))) (.fork (leaf 118209782161559) (.fork (leaf 105015642841239) (leaf 114908697043081)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 139103053717661) (leaf 144476007398866557538517150))) (.fork (leaf 4407775) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601379020)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (.fork (leaf 4506029) (leaf 4522493))) (.fork (leaf 123710025212121) (.fork (leaf 12080734260) (leaf 10537361547)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 94018647187587) (leaf 152334099125940578825207992))) (.fork (leaf 54431396159491) (.fork (leaf 28039358603267) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 93696104703966975552176150) (leaf 12080021539))) (.fork (leaf 54429248413699) (.fork (leaf 67626072694811) (leaf 4276581)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 115457138711701987074490430) (leaf 4211071))) (.fork (leaf 4309251) (.fork (leaf 4325715) (leaf 102762974726246480931749908)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 135804653068439)) (.fork (leaf 136905775308983) (.fork (leaf 13087703092) (leaf 124808194449539)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15369789635) (leaf 13087334531))) (.fork (leaf 12644987756547) (.fork (leaf 109963242962996) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 131404458746023) (leaf 127005338443943))) (.fork (leaf 105015642742935) (.fork (leaf 84122774184073) (leaf 141303419314385)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 132384387839312852956790934) (leaf 100615985504407))) (.fork (leaf 4325717) (.fork (leaf 4309349) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (.fork (leaf 52232641437727) (leaf 4243835))) (.fork (leaf 4260183) (.fork (leaf 4211031) (leaf 35737953558581)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 141303419363537) (leaf 68727329300533))) (.fork (leaf 69823350956063) (.fork (leaf 69825364353055) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 113261912113206) (leaf 100065759117336))) (.fork (leaf 100067638165556) (.fork (leaf 88859811120682653817520134) (leaf 12214755382)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 24741897609229))) (.fork (leaf 70927023825007) (.fork (leaf 33538124849165) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 6913024067)) (.fork (leaf 4496351235) (.fork (leaf 6644326435) (leaf 4211063)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 13087719478) (leaf 99517816152213))) (.fork (leaf 43432789794823) (.fork (leaf 4358445) (leaf 4342093))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 61029808365639))) (.fork (leaf 61028197556295) (.fork (leaf 84023517546404981246148614) (leaf 4362575929)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362543153) (leaf 4243795))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 4260119) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 113263120072776) (leaf 122610110881943))) (.fork (leaf 100066832859176) (.fork (leaf 4358439) (leaf 4342087)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 4473255) (leaf 4473287))) (.fork (leaf 4473223) (.fork (leaf 4489647) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 876579) (leaf 66528440393817))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 125906229502117)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 12214362166) (leaf 12214255627))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 250) (leaf 2)))))))))))) (leaf 17))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨extraU3, (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 10 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 18 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 17 (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), extraU1⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.bitC 0 0 4 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.conC 4 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 48 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 55 0 56 1 (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨extraU0, (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 0 (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 2 1 0 (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.sepC 50 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.sepC 63 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.upC 0 0 [1, 2] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 0 (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.bitC 13 0 2 (by decide))⟩⟩, ⟨(m.bitC 41 0 2 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩, ⟨(m.bitC 41 0 4 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 2 (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.sepC 4 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨(m.upC 42 1 [46, 34, 10] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 2 (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 0 1 (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 59 0 [57, 51, 43] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 3 (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [42, 50, 2] (by decide)), ⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 32 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 27 1 0 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 54] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.sepC 46 (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.sepC 29 (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.sepC 56 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.sepC 52 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 14 1 1 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.sepC 30 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 39 (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 36 0 0 (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 1 (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.bitC 23 0 0 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 3 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.bitC 3 1 2 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 1 (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 1 (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩, ⟨(m.bitC 58 1 2 (by decide)), ⟨(m.bitC 42 1 2 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 1 (by decide)), ⟨(m.bitC 24 1 1 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.bitC 38 1 3 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 1 (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 42] (by decide)), ⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 0 0 (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩, ⟨(m.upC 47 1 [46, 45, 43] (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.upC 32 0 [40, 48, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩, ⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.bitC 49 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩, ⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 2 0 [3, 0, 10] (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩, ⟨(m.bitC 41 0 3 (by decide)), ⟨(m.bitC 49 0 3 (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 2] (by decide)), ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 0 2 (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 0 22 0 (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.bitC 18 0 4 (by decide)), (m.bitC 34 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.bitC 18 1 2 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩, ⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 26 0 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.pinC 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, extraU3⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfc105e0827840407056101018081e1c021cd10d004080e19a20c0080fdc07ec188200c100f3801043f2201df00ffc32041a8219810f408007c09a2056102708278431c21bc107e08080416421ee107b082d04016e1ca10708407ee172201e30628833043aa20d5102a88070403d718d10dc08060432a2058104d08254402a21e5104688034203c700410087807ba038f1f510f80802041e0201810ca883b040b0209a103608750412a2038107a880544358200ef0d5086e44038e0c4100f1831041722011300f5807be1c0200c10fc882d04394201ef00fbc6f0403e703210d00407be1c020b210708802dc3f820fc103e08680203d700410628875441ca201c10f284078e03c601e78628833040ea205510da8871040a820b5102c0826843a82015106408220434a101e386408077c008101c780e38310406a201cf00efc0d4411020cc10ea8835440aa21ec100edc3c040302195100ebc16041342095100a88074e3ca20e5080e7c194434a20041052880942038f0c8105c88044c038e01cb806086a0438a20c5105a08330408a2085100284071e00821f910091c380401820b410065872843402032103e086f041f820b210fe0802dc154100cf87c881e44372200cf05c88048c02d71a0107004048e0f820fc10fe0802dc37c201228067c033c10c200ab027080f0402d6018380c1806ee072201af869086a04035e0d210d40802bc016e01bb00998158418020e61017083f0439c2001106708100403871d9100dfc364416c101bb8d1082884036f01a30600406be112201af00bbc164402ee199105708300417820ba1017086f0407421ce101e08264436220ce1005b8064436c2021100d9c7a441d22069080d7c6884144201ab86008069e178201a3005b86f04078101a385e083984033f1bc107e0871843522018b80c58066e01820a91014882d0203171c9102488380406421c610d008030419220c0105a08700436820201050082a820307056100bdc22441fc20d210d40805ec02ee1a810d10802ac0642009100b087c4438c20f1101e0802dc18020ba1073080b84380203a107e08738404020711000886c4414020b1104088060c0622018b07008064e340200c104b08744418220d1100c98065e01821f4102884064e0822191104888063e168201110f088384203170be10d0880084042206110eb04060e1542074100c18061e34220a110108870440041018387008030412c20c11001080f8416820f410130805fe08221a0080bdc288402ef040100b9c204402df011b0008405ae016e1fe100adc3484350201430d40804fc3502015b00af8059e1c020fe103f08158402c71a0104f083f040f81015f809b86f84014e1bc100b087184078200cb00608300412c20e6105f08001c1f82002105508798407c21a610ef082d0202b71d2100a3c3784028e0e010fb08178437820fc101908718402af1e6100658698402a719e10d004051e36c20b610cb080d84028e014f84f087f040297002100f081582028f056107e08138431c21ee10de08080401960b2107b0804ae15420ee10010404fe044206e10200804fc0266012a80a1c048414421ae10200804bc027f0137009dc2b8418021b6101708738419c1013782b0804ce015604e08097c1004025604e10c7086f04040208e1007087d841ec207610db082d8406c21d6106b080082025705610cb08049e1802096105e086f0402c100cf80598033c0247012305e082184180101238de080c840016000700608718401960aa103a08045c023f1e61008dc3f041cc20c00808bc198434c20a61013082d02019f00cf0075c718401d6011387008043e18c21a0101008118201d71bc1030082f04017d00cf806782184000e00c10d40803ac02071a8100818042e350200610fd086a841b420ac102d0833041d4201078cd082684034101038fd086a8401de0fa103d0803fe068200fb8fc086b040b0206c10ee08370401ef06410079c2504388100eb8dd082f0417421bc101d080f043b4200e706d082b040b4200eb0077c2b040b420cc08075c7e043342058104d08750403420c810f5083a840d4200cb05504039e354200d70071c2a8401bf02a10e508036e00420ca105a04035e018204a1045082d04014200d38f9083c82019f00c703a08032e018207210d9082d02018f0b21050086f04040203210e008030e001600bf8200802ee35020c010e90402ce016600b7869086a04016e0d21029086484124201210f10838840c420020805bc6884144202210e1083084084208210010402ce3f820fc103e08002c015f03c10055c6f04014f0bc10600401ae00d600a380498027e06821f810d60816040d8203810ee0837040096009b86208790402821c4102e08025e338200408025c19041382004a8049c2b0419821cc1016081304011f0c4100e087b0401170c810043c010401070e81003fc26041b01006b8035801ee188201810760816040d821d4101c086b0400e70073003bc2b0405820cc08039c7304198200410260801be31820c808035c6e041e0208c1038086c04020203010031c018c00cf00c10fa083d040e8100638da082d0200bf078107c08320400b71d4106a083a040b02198104c08150432820d810021c310406820043002bc750400a605810f20815040281005381a0875041a8205810cc0815043282004f83208012e128201408021c010c008f1e41072087102008706410d2082904007f0041001dc0904388100138009800de188204410420801020027038106c081604130201810fc083a040026003387c081e04190100138dc083c0400260017800b800be0d021d81000d8009e004e002b81c0876040b02198100c087a0437020b81000f4009e330204810011c7a043901001b81c0876041b0205810cc08260403021e8107408006c003f06810d4082a0405021c80800dc32040902088107804005e01021f0107804004e0e021b01058080c043a020d01028086404120201008007c7804000e000b8700818043401000785008080438020c008001c10041001) (ReplayFast.packedGroup 6 0x98101c08770418120333804d81902065f098104a08270418120140818bc0c5c06570609014b87104064f1ad10191c16040a81031787808682437e20317018fc242419021909018dc16043a810317808487824060d02fb817d80c4e18820d2101898382438120581036086b441d8202970d0440c4e0f420313062083484030202b107048150434121a5103048102411e2080903f840c4e0b021ad1014b8682432a209a100a88694408120313062083484030219510760828240b0209a1036082604041201510e04830240f421a51020481fc4101200090ff8823c206270ff103f840bee0da21bf1017d8750435a20c81014b80bc417e203078d2880ac407e21df102c08660413021ad106f886bc40be203070340872040616030f834087a8433e2020f8640872041a82020e8183c27c403e21ef0817dc0bec0d020307034083bc40de205810cc08750435a21af1064087204052e06510185c73c415e103078e4080c1c0d021d410d6883204390202f10e78833c2060f04f102c0826040a8218f1047880c0e068202ff84a0879040c8102fb82c0803c4056202f783d087dc205e71aa1014387e84374102ef81988334407a2056102708278437820fc1069882c843dc202eb803182a8205cf0f7103b88708436e2057105b88380404e202728171c0dc43ae21a2106b8815c405bf00c10cb8825c405b70aa10590828043782020101908700405af006b060040b2e1fa20283010380c840f820171023086f041f821ce1010082f043ce20531049882c843f820e71063082a84003606a1012380b2c05a700c10da0819c205971aa105608774400c21a71035880b2c048708b10180862c40a0102cb858080b2c1c021a810fd08042c354206a1012182a841722010f80878032a059702cb0167c36840b420ea08165c29c40b020381001b40b0e1f22026b043080a0e3502028300abc09c402ae0207019080b0c058f032103e08118437820fc1010087d8416420c610db082d840196014f050881d0205871bc10cb087d8436c1015787008055c057f1c6100554055e02660157015dc6d8416c202b78cb080d840ac201e107d880084374203c10145c6f04178101578fb08178437820fc101908055a05071c710638811c415020871014083f44050601f3860080a1e01820bc10e0086f04040200e38e3080f0414020741007140a0e3542028307008030435020591014386a0403e60e010145809ce04fe027280f9c2c0404ee1ab100f983804018205910448801c4051e0aa10590867441b621fb1050080adc16420a010de08080409c21c0102b083ec4374102b78de080e841f821ce1010080c840b6203c104d8806c40f621e610d8887004340202110dd0867840d620eb1015b832c4396102b78e8086ec40a020bb10010407ce03e602b38ce882804074202010cd887004055f05910155c7ac4076101f3855080a3e1c020c0105e080a3c378219e100f940a1e3b6202870137c09bc054f00ab0151c0c8402d5026f8cf0809bc35620c010147c03040b220ba1073080e841f8201b10f3083ac414c21cb08143c2a84164219d106d882804378203a107e080804064205b10cd8826c403621e610e0086804374219e10f58869841d6206b10d5880a1c05171a8103e886f841f220ab103d080a2c0562028f014fc0ac402a2058104d086b4432a2029b878080a5e0d0202938240802043901028f82c081e041f021d41064040a2e0b420da10d2840a1e39620b010658812c431620501045840a0e01620f910df0809de04ee027f819081184378202010c9882c8418c2027b85508017c0e8102778700809ce3402026f8cf08300434c20e610133c3f043cc10263813186a0404ce026b8f98806ea04cf0f3107e84098e0c620f908009c1cc436620b31019881e4419a203d107c88158409c21d3104f0863840026025f82708278431c21bc107e08080416421ee107b08006e15420741006fc037c018100138de080e841f8202010d50834c40a621931049882c8402621e3103e0838c43dc20f61031882a840e820013010bc0304154207410d18828c4004202168009c087c0026024780608164404621c3106184004e00a2001300e3c03040862083100884004e006200130067c018c00d70e010fe88680200c700c10e488124400c5001387e88081c0026005f808b80302002707d100098017c01821a81003586a0416021bd10d4082c04350200cf062086a04038e0c41006086a0417a203d1012386a843f421b91000d8094c049600cb012dc1d0404af0a010100870043ba10253805b8077c0781001b800d8092e38c201df8de08009e17821dd0800dc032c00360681062083744047601cb00138088e01821a810fc886304044e0b410ea88014439420d010069817443b421bc101d080f0433a202228013c01043b020026800dc006c045601cb002087e4416821ca100ef832043a820d4102c086604030205410f408007c09020f01012582a8416420a010de08080406421c010127c081c1801024b84e88092c03a21c408125c754403f71ed100a04071e038e0e01062086a0403f60247856081684047e024386d082b040b420cc10fc0866843582058104d081b043a821ad104a8805441d820c81000f8220409020e51076881b443ca1023f866087e043582023782c081b0435a20ec1011b407ee372201fb0115c7e043582022b011dc7e043582058103608750435a20ec10640808de003e023385c0808be09021b808115c16040d8208810091c6b441d82001f0105c12041e0101fb8d50800bc03f60c41010586a043f2201230113c214415a21cc08091c077c00a2012306408350433021e81000f813440ac204e104f08638437820fc1010082c843dc20f6100658088e016e021f81018086e01820741055081144042f03e105a04080e05a200208091c2e4402461c610f708318437820fc1010082f0413c2046101014082e041602138340831040f82046107e08080413c20c6102b08072c09a200410e4087604041f19810f404082e008201cb0e3087b843782)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa103a08085c043e06a101238017c325201c70f2480b4c07ae042f82d083684085e03810ec08160433021f810538824a4328219010f1480c0c025204288217c00dc1982042f021bc1a040b420da10077810dc08af0da105608168419821f810cd08160413421a2900d08114e3d921e28821bc7e04334204370227c31043a820e8102c0826043f020d810113801dc00810437821b8112e35a21e8102c0866043f021d81021fc3104087e044784288110e1c521cc0821fc089c10a20c81021dc33040c520040821bc160413421c810d148068433e204338750828a400621ec88217c7e0404521c2902c0866043b820c290181810a207af19c9041481404340200290fe480bce3162010081e1c0f0c3c9202f281e1c0f0c07ae042b82018105e3b0204170213c0e043b0205810cc0806043d0202970dc04105e33021e8103408105c08470fc9020fc67c40837008101e4873c41e020af10ca8826840f91041782078104e17021c808207c0e043b020d8102c086604130201810f4083a04052e040b87808101e17920c808201c00dc07d7007b034080fac09820cc10fc08160435a203ff81fb80fee01021bc9078040fde0d021c81024080fce17920f0081f5c0fac0d020c410e60801dc07e603cb8620875041d02005702c0826043f020d81003b87304079503f386408630431a20233002086e043b02008101f7c6604004503eb8fc0816043a821ad10640808cc07cf1c81004080f241e0103d78164809fc07ae1dc906e481724339200a302d083684006e03810ec0836040b02198104c087e0414e209c9074086404039201c10f648320409821ea1076440f5e07ae027b8fb08178419c21bc107e08738438c21e610fd8809ea07af0de101eb80f8e01c200110de083f04078205e106d880f7e36c20b61055081d0407b70ee105088008207af081100e183f840ac204e10de0864c43ec21a61036486d82078702f3013f86b24059103c7839880f1c04e203c301e9c0a5c3d02198106a0876040066003701e7c31040c120d51014b80cac35a21e8102c0866043f0205410ec08330439820141056480f2e3da2004081e3c1f44076603c3816480bcc04ff027f01dfc3804350208610e6486dc43a420d71037086804064207c1023086f041f8202010fb082c8413c21fc1063086d8416c20561006580e240255027f813f80eee1c021cc90d00409fe112202c68179c0bcc04fe05e107e08798402a71a6100a9838020767029706648132431921ad101d980ede07021d8102c08660403021e81014b83b4207670581001b87e04198204c101d7c310435a21e8102c0866043f020d410ec08730400ee006f803780102074708c9012f80e8c07571f61067086f0439c21fb101d3c71840782001a81d1c0e7c04e20b610db08030432c2036101bb81584029e1bc107e082c843dc20aa10e5082d043bc205910064864c43ec21f4905b086e243961039f8ec4836240ac1039b87a481d24369202b281cbc2d2406921d49015940e0e1a9205490ca480ace0ae201568161c6884144202210244822243842094906108748419a203d102b0827841f821ee10dc88032c00270d210d408722434420a210644871c402920c710244811c41502087101408748400261a81016180acc1c0202cb0700809bc154202a702c88081c01bf032103e08118437820fc101008142417821fc106308037c05cf1eb10ee840b2e0e82026f80fb82c8205671cd100f980acc04de0aa08161c2f4404c61a81016180b2c3c9202e70d4083924070603938324869241901038387e8875041d02058104c0815041b020a4901c180e3e1882038b812480e1e3892004081c1c0d5c06d7009b01b9c0d041a82005701a3c2704330202778ca08190206af08c10044806da05cf02e3014140b2e18921a81016580b8e01821a8102248212405c61a81017386a0400920c210fc4815c416e203570177c3e240f1201908173c0b9c350202ef07008030404ee034701b98164406d603570179c09c416c21b6101b08658405e60377827080f0406f605608179c053c05e5036b81b580c840f821bc107e087a243ec20b2104f087f041542037705c480e0c16c21b8902b040e0e17120b610db08358406ff0389001040dde04e2037701bdc6d8416c2036100f08008206ef0b61077081a4206e71d8906c480cc40ac204e104f086f041f820d31059081f043dc2036f85508018c06d70e0102c486802068f198902b882dc4068e03578fb08178419c21bc107e08738438c21e610fd882a840e820271002f40d1e04e20347013880d5c06cf098902f08338407420fc10e70806c43cc21fb10330803040b221cb101b1c298403120aa081abc2d8436c2036101ab80d7e06b61bc101e08008206b7059105e087a2437420fb1034840d5e1dc20353800382a82068f034701a7c3a2416c21b6106b080cee06c2002081a3c0f043f8202f38de083f0432620b210f70809ea04ef06890d4482a240ae20b7101448046e02361a908177c722419121c7106388122408e208890540821c405021d2105b880bbc3502026b07c8818c4036e1fe1004487c2411820b01013b838040fa20272813bc09dc05e6089101a380d2e18020bc10e0086f0404021c6101e0828040336021f03a040d1e0b221ab101a38164406960e0102c886804064207c1023086f041f820201028482f0416421fc1063080cea069719e10784830041d62012705d080a1c17c2000701d080d2c01820591001080f0437821931049882c841d620aa10530830c206970aa100d880f84396103478c9881c243cc21bc101d083f0436121c6101e0866c43b420b090730836c406121ba103a087ac401b700c1006d80304154207410e08800843a120ca10e5082d0201b70aa1006d80d0e01821ca10550802841a1100db81508036a05e71a81017980cfe0b22056102708278431c21bc107e0808040a120bc1059087b841ec2033b8dd082a840e8200df0f5840bce17a20ab103d080bcc05f70da1017d80c5e062e032f850480cbc066f034100c0828240b02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27101edc2d8407b61b608249c055c3c320e6906b4838640c321a190249828640a26054b8200828620a270e0102c88144c0432054b00b4870640aae056b07008112402be089101b486fa4018202c70133c149c16c20d9107d88078437120e01043080d6c37421bc1073080c841f82001103b08045e0fc21a008163c35c40dc202c701dd8045c04ce014786c880d84029e0fc10008879843dc20761006581b2434c1026785b087d8419c21bc10e70871841e2203c10fd88032c0e8202170508800840182074105508086c1dc2011105b0809840bc202670d304045e36c21f6102f08338437820fc10e70871843cc21fb1006581d04022e0aa080afc057c028e0e010fb483da40bd204f701df815dc18020e0105e082e841cc202e10e0086f0407420fc10e708080438c2099100088798419c20a01006582d8434c2057b02c882a840cc20ee1060c81a420af7041903b0415de0422057380fb86da2028f03bf00038141c028d015f8734875a40ad21d7104308057c0adf02bf00654057e0ec203e282b5c05bc0ace056b029386d8410c201bb04b88057a0ad70861029d4159e0bd2081902b1c7cc40abf1f6907b4867a436e2081901c88156e0422019f8db48067c38d1055787c48006402b5054b826f8150c3fd20fe903f4821840a7605270db08057e026e0ae10d088057a0a2704d307008144c0a87059106e48149c36c20b6103c48150c0a360527003886d8416c20fb100f08152c0aa701c30dd08153e00220fc107304152e0016032103e086f041f821b69059087f04042205070034800820a871be904f48150c0a8f1f6907b4808420a871b690654871a4378203a107e080c8413220011000581a4417d21d908289c144c0a7f0f8900adc149c16c1051382738144c02b6053b8293814de36c20b6100f086e240a67000701ad8141c378204e1015b4056e0a361fe100ad4144e3e62000b019081f0437820fc10fb082c8413c21b6105b08141c0a26052f8448814ae06c2014e8289c15840a26051b828d8149e3ec20ce10291c6f0439c2032101708147e00160c00828dc6d8416c2051b019081f0437820fc10db482c8413c21fc102838158407121a11001087a440421051b80058145e026601828289c68443b9203e9027bc3484350204f7069086a040a06015b86908056c0a1f062106b88063e000e05078060865c43bd20e108281c37a4384205e90f10867a413d201e90db8810040a060e0102c88300417820ba1073080b8438021bc101d083f0439c202010190802443e221ee90774871841e2206e904c88004419c20a0103b082d840a0e0197820086ba436c10507834882ba4340205070285c03040a1600c100cb8104405d2018e8285c1d0402220f410130810420a0f1ce906748114409d218e904744140e18020bc1027fc6f04064204fb83f0805aa09ef00e901df813ce3c420a210d708002c064207c10de083f043ec209e10277c6d8409d7196102b04139e3ed20f6903b48772404221b690e3486f041f82032100088002c102204e385b48680209a70e690eb4835a40ad219690eb880da4155204d3026fc38041cd21d6906b4815a432d21d710f54837243cd200e10d3480044378203a107e080f04136205e10db082d84067604db8f48825a43a0104d38ee4805a43cd204d300b7c38041cd2066901c887cc402de1d908269c038434d20011022486f0407420fc10d84829a4078219b10134876841cc21c6902f0836c436c20b610269831a404220469026bc7a44004104d38434801a4395200210184877441dc21eb1068480d0c3f51049380588124c099f00330ea0835041d0205810cc0826040a82194106c086b240657003700214124e092604a30209c1a0408260ab1019586b24065d032b8d6483c040f42032a8209c00dc1082038107d4876041b02058104d08660413020181015881ea43d020e8102098132e0d020297078086e043e0204bf836887202082705a90dd48104c0d0206d10df8836a439020c810fa880d4434a1041381db822043e02008f0e4082ea4001104a3825181a04006e03810ec080ea41b0205810cc081b0413020181015887a043b520e81014b8794408260ab101db4104e08260da9025f8131e07021d8102c08660403021e81014b8130e0d020233078087c04390104bf84408320208270f0102d4866a43ee203510fa88104c190104a3855886b24053e04a3014dc2544135205810cc0806043d02029a8251c7944094604b3862080d0403020a0902c08260407021dc1060480c0c096604bb8f20812de3e521c408259c0bfc388206410520812be36a200408251c3c040352029701958394435a21e81027886d4406a205810cc0826041e521f810251812ae0302054107808129e0c1201408251c760431e2047a8249c7aa408be1ac901e78119c1ba20493024fc340409820ea9035483c043552032f024dc123c155202a90c58872a4095204978108826c407420ca88249c120c19821d5103a880fcc18820a090197807ee130201fb0245c06041d82048b0247c06041d82058103608750407021ac1021f4122e0b0206c10c5486b04090f08a90ea8407ee181201fa8241c6b040d820ec101f94119e08ce047f8fc086b040b0206c10ea086b441d8203d68233c119c3a821ad101c087704060603d70ca8828241342098100548302408fe02ff81a080bfc0281047f8e208090408f70c4101a08010408ef0a410f688190439821d510f94811be158207288233c1604030205410dc08119c08d7046b0fc0811bc08e70f290fc081ca43aa1046f85608730208d71cc1012081d44388104678c6883204081e046386a08010c33021940822fc00dc07021d8106c0816043302098100c087a041d02045b814b86b2407af0f0101e48017e0d0203c38e4081204078f1b81078082e04080d03a38d9486624165203290e94834a41e6203a3029482b04078e027101e18380436620b310198876241b1205610270874c413c218e10de080e841f8202010f38814c4326209310590804c43c6207c1071887b841ec2) (ReplayFast.packedGroup 6 0xf7106dc81dc40b721ab90cdc817a43c4209b90cf486fa4037209e900f486dc4051e02738690878840e321b708147c24841e3202710147809cc0aee0741014182c84076f1bc101908081a04e71eb90139815dc018203b701418081c39a20321041c81184378203a1010082f040ba20531001c86da432621f61059083f6402620bd90f18831840a8e0b610db082a8407b20eb90350818ac0182024f0060838e410a2048f030f8188e3d02044b0309c66041a81061f814b8187c02d205f702178184c0c461dd900888071c04c200670ee887d2415b200610e6c81c041da21f01031d8193e0d0206b90d5c872020c770ab90e14818ec3852064f032181a0405721c29031f8193e11020da9064081ce414b209a10e5c418fe0c7e0c810ea0829641a82058104d0866040c9e06538c5c87e0418720c4101138214400820cc1065c812e40c5208b9066c4193e0c9e18b9061c822e409b1064f821c82724017202d90f9c418fe06a2063f0325c33040c8f0f5104d0866820c87038106c08160413020f390740832040c7f03510128418ee0e7204470d9c818be0b021f808127c6b64049e0b39022881fa40c5e07e902a3818de316207688317c2d0439421c310da0864e411620ac10049801ec014603b30d8087e0433420ed102c08268437e206d10d68868a43b8207c900d081a040682030f0e4083f2406720ea1057887b240c5e0633862080b040982008a8317c0f643a720e390fc882d840c821f61069c86f041e2201108315c18e40a72076903f4818ac35b2024f806081d0415420451035082d0406861939022b418ae10a2062b0313c214403921cc08315c24e403921f8102c0868a402721e39016c814a40c3503b781db803040c560e39006080a0c040e1cd10190820e408c21bc101d08080436d21f610590828e41fb20bd90f18831840a8e0b610550818e41bb2062700888071c04c202390d1c823a20c571ad9022880a0c040e03210230818ac3ec20ce10de087384064202e10127418ae378202010db0864c416420a39063082a8416821c310530808e438721f4881dbc00dc07020fa90ec0836040b0209a10cc08260405060c39021c827241d0202070e6880c84107204610de080e84040208e10f388174400721b690c9887f643ec20931059083f640fb21bd9009882f643c620c6102a382d8436c20aa101ec81a84076e06278060868c416821ca1030dc16440a120bc1017340ede3bb203b703f48186c0c3f00c103f4862c41bb2061f0311c6ba404e21b60830fc0444038e02610474817643e91061b8c588114433b21ce881dbc05a4076e061384ec8372409ed03b780ec80edc01821c31053087d243db20ed881dbc2d04076e00c102c88184c0c2f00c102c8838440e821e1106184184e09420c31055040ede3f52083101308114400ce0529036c87d2435b20ad9016c8018439b2085103808336409b203b70c6c8220411b20e290640409ce3c92056f014140a3e0c161bc1019087184040e00cb0141c3804350202830e1080d4c051e0b8901394182e0b221e890fb081a4416c105ff806c87d641eb207590dac82d6406b21d5906ac8156432b2095900ac879643a320921078c817fc3c920271072c8182a0bff027102ff8183e3e92060b8c98879840c0f1bc107e0817840c071b610cb080dda0bff06590d648167c0bef03d30259817dc0bf70881025983c020bef1b8102618178c0be70c810ea0829641d02058104d0826040a821a5906c08310406d605eb802b817ac0bdf0c4106408750414b205b7002b817bc08ef0c4101a0875041a820e81002b8160433020981079487e040a82194106c080c0c00821c41023b417be0b0209a1012c87e040a821c59062c87544159200f282f5c7b441152085102f3c31043a820d4102c0866043f0205410ca08089c19820303002082b24388105e382c0863443f021cc10ea881d440baf04b302eb8130e3a821ad106408130a0baf0f0102c0807440b65059f81e98167c0b4705a302eb8177e07021d8106c08109c0b02198104c08116403021e8107408172c190105d7801b816dc0bae05db8d68813c40b02098102a0863c40ba505d7814b8171c03020a0902c0826043b820c0902e9c011c0b4d05c78dc08171c0b97068102e58173e090201f10dc04172e390203fa82e3c1164190105a3801983a040b4605b78ea0816dc0b870c4102dfc3a0400ae0981042c816ee1b02004082dbc16bc0b0219c10f20816ce0a821c4082d7c75041a8205810cc081504328205a7862080d040b4e05ab84a080164028105a7832087e641f32079882d1c26041b02003682cfc119c1ba20bc901788103c1e02018102c08163c3732059b862080d043a821ad106f887704190202970f78819041792059387808164c179209f105cc8268432a203fb034082f241e0209f1024083bc40b2f05810d68872020b270a0901208260400820c09052080bfa0b1f1d410d68837c4190202970f7882f241e0203990ca8826841731058b800c801243b320d990710816643f120921078c81c6405de1f610de080c8438c20271013dc081c0196027a82bfc688414420221024482224384209490610874840afe0587869086a04144207190e90415fe3722057f02c1c7f041f8207c10103802ba0aff00b70009815de01960c610100811840aed03978ccc8266406921d4900cc87a641d3206990e3886a6415320299038c824841e3203970065815dc0af70321023086f0404020b2106308141c05650577810380afa02bf1c99064c8126411320d2900a48026436321f1900af80efe1a420d29078c86c6202bf03a30249c34841a5207190d8c40e8e058e092105e086f0438c202b28161c2c64063202c301cdc6a041a52057100a440b0e05860d2102b8876241b121989054486dc43a321f8906b886b840dc2056104f083f043dc20d190159c032c07070383028c864640566091881c1c0e0c072f039701cd80e8c1c02057102498057c058f0e01008c8774202bf0bc101708700437821ce1010080f0419c20a0102b5c2a840e82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58104c0862a43b820c09045487b4405fd07478f5481d0e0966073f855883c020c7f0885034486a24010a1f05078281c14360a0b050182874141a0a0e05028286414120a01050f0282a240c7e06fb8690838140e320a88831fc24841e3204cf0138818fc0b2206fb0395c6d8432c206c385b080d3c37120f610100863840ac106fb8fb0826240bc20ce1030286f0407420fc10e70808043dd20a690d02828141e2203c10cd887684136200f903d88081405c21fb10e02830140df60aa103a081a843d7206c301e981cac0b2202830123830c411f20e790560810bc0f72030f0345c71e4395202110c5882ee40d1605e381e9812cc0bf61b8102618178c0bd70c81052c83a04134209810d2c83604188205ea8345c1684006e044101c083ea4098e058104d087e0434b208a90c80410be1c72042e8395c0a8400420f79021880b440f7206a30363871e40d7706f3001b81aea0d87045302c8838e410a206c301d9c0a0c048e0c31047c839e40766042f821780444177206730202822c208a707b9016880084382202310150823e415820453041487f8439d1045385dc836840b420457001b80e043b0205810cc0829c413920452837dc19640df608f9056081cac3d7208a1034580d040f7202d1001082fe40e6e073b8e3c872a439d10737804987e0404521ac102c0866040d821ad10ee0830a41b820297032082014138203030002810a43ff20ff906b086ec20d170e3902278112c052e068b0399c28c40ce600210dc4805e4376207f905dc803bc3f02022902c0866043b820c29018180d041b42042f021483e8437f206408395c1cac0c2f0507030b41cae1c22062b05fc81a84048e072b0d7480fe43bf1072b8fbc818ec0682044f022580a5c0e56072f821782ee4316208288395c71e40e4f0093034387e041bf205810391c77040c8106fb829481bec0e3f071f070886ee4054206ca838fc228405a2071b8684833e4004106fb83dc821440df61eb90450834243b620869067c8008408621b790e3c81c5e127201c9031387e040b021a29009c80b643c7106fb870880a84004206df036c87e840e0e0211037f817e433f21af90e3c81a5e13b2062700b487e040b0209510104827e4127201c900fc418fe0c7e05f782e8876840bed063f831f81a5c0df6070f82c88384433a21fb101d0873843b4209910670834240e1e07138f9087e843df1070f85b081c2e19f20690837dc0a840dce02a1037181b6c378203c1001080d840dde03610db087d8413121bc101d0876840db21fa1037d81c1e1822006902b086d843ec207038de0813820df706fb037fc13841df2056105f081be20df71af90e3c81bde359206f383138027a0ddf1b61032c83384049e07408373c1ee40dce08690f9086ee40d9e1ee90375c6f043ec106e7836d86f043dd203c10ddc81b2e15f20020834bc7ae40d2e02a1036581b8e3e4206cf06708738405c206df817c877420d9706cb036dc17443ec206d90fd081b3e0b220b610db083b840d2206cf036bc1384078206d382b080dfa0d9f1bc10f4441b2e37820a6901e08008407b602d103dc81b0e0542002107bc810c40d4606c30363c73e415b106c38e3c81afe0d7e06bb87d48760413421981021c827240d7506bf801b8189c3f0205810d14804e40d770529015080b64004202d103dc82144127201c90f1c41a5e1a121db10434833e43e42060b0de080f0400420361021886d840d2e06b782c881ace36d21e890fb081abe042201910db081aae3d2206a7874481a420d2f0ce10de08738434f20ee90fd881a5c0d471f61067086f0439c204e1017081a7e0ac2069b8fd0877420d2f0279023c82a8409f218f9009d418fe11f20ac1031f81a4e126200f902fbc6f04074209890301418fe0c3e05910f5c818fc0bee03610168828c436c207b90fb08262419c21bc101d08738414d20f110cd880b843f62068b0347c19641541068b8fbc80444038e0d3907bc81a0c0d0f0093049c807243f020581009c81de415721dd103408164435a21c8105e887ac20d071c790dbc862c41772066f81a083684158205a1066087e043342058104d0825443b8201510f28819043e5200d082fbc19ac0bee066f02c88180c13120ce101d087384336209b105bc81ec405c21fb105508196405ce01e10dd881a0c06f21d790d64862c401461c788341c77440d6219790254875e20cdf1bc10470814c43ec20b2105b082a8403c20969032c835e41162007b05dc8190c1b42066f033fc2b0401de05a106d0819da0cdf0ab10337819ee3d4204c10660819de3f0219a102c082684345201a10f6483b220cdf19f100eb8199e075e066680ebc03bc0b420da10fc08075c334105f7801080f04378205310fb082c840af2060b05b082a841b2206590cbc825e4359208b102fb82ee20cd70869033587ba41e2203c10010805e40cde0673854486ba436c20989067080e8439c219b101708197a0cdf1ce90088419ae37821f6105b0879e43d22060a831fc1a84050602470618839e41dc20b610fb08262419c21bc101d0873840cf21ee90d3c83ba41e2206e90cd881c4414f209b10170809e40c7e065f82c880b9a0c7f089105e8818fc0f72065f05dc821e415620079003080b3c39d20a7100d0872a40b0209a10e3c86b4432a20667834080a5c39020663836883b420cbf08290c58871e40cb71ac90187c028c006e044101c087604084e05810cc086fc40da20a7104e4818cc061e1ec9063c418fe1c7201110d74818fc0caf08290c58814e41bb218e9023c418fe1772087906d082ac40b420079003080b3c14e201a10fdc81604134219810d688254432a219a101f880a5c32020e51076883ee43ca1061f830f87d8416420b61070883b840c2d061f8de08180c0c3e1ee903018262419c203a10e70826c43f6207410708819640d420247003d818ec0c87044f02258116a0c7707b9022b86ee417721fe104144187e19c2062b0127c73843f61062b806081d041c221e110141c164438220c308147c1ae43ed20f6901dc837a43b72) (ReplayFast.packedGroup 6 0x36f0cb086d843ec205e1067086f041f821ce1019083ba438c21a910170809ec1c0200c102bd8348405ae0e05042481dde1c0200c1034486a243f89057b87ac83f1416e20793809d86f1204f7027b0700803041eb20fc503e280b0c0f171ac507f086f1204f7027b03c58149c04ff027f05e241e2e138a0861003fc04ec02e5027b813d817be1a4202c301e2409ee058619c5013d40dbe15121d190d7080dbc076f0cc5016180e8e0746027e81b7c0dbc096719610db040dbe3ec205e1067086f041f821ce101908718435221fb100cd80dba0f471dc506e2805140b8a06e103a7c224432c21b610fb086f041dd20479009d866440a270e010db08144c0baf1b610fb086f0409c2016104b0815820a271f610014807da0aef1fe10448815dc32c21b610fb086f040a26077b870080c8402c21a010014825820a27013b0093415de320a19c50161827141b920861009d8300417820ba1073080b84378203a107e0873840e220011067081d843ac20b8905b086d8437120d61036b41dce0ee21d59040c80ace0586027f015980e8e1a4203a30690802bc1a42077303c3c00643f120527017741dce0ee607870690810040aee0513064241e1e3312057683b9c788436e2026782008144a015f00b704908321435c200af0690802dc12421fc10d70820041f8207c1000540e8e09320899069480e8c363102b380e287b143e32048502bb409fe1d8a06c50d6282b14143205778690815dc1a42027f069080314056609210df08099c0a4e0b610430805cc0266013b02b0813de1f6205528133c099c09ed02b38090821841bc202b300a3c02bc016d02b38293804cc0575027f8d7081b8412420d1906f0809fc05661c610f7086f041f8200e10fb08278416c21b6100a38070c1022075b857081582028f0147027bc7f843b9203e906e480e4409ed014784488051a0aef0801016280b2412420d1902bb417fe1632039b02ff834840ae2075b03b3c73140ae202c883adc746435c206e101cb8127e05860cc482ffc0884091208890e108252418421d2102ff818fe0026056f8d4080b0c1fa100138d4082224051f0d210d40828840442014902448708412920c210e9083e440f22028f0dc88004c10c2056e8147c02dc07821fc10de083f04178207c1000586e44180105ff8009815fe0afe058b869086a043442019b0510415fe19a203d102b087b841f8209e080afc1314318a0371004c875c40c421a2106b8824840ae20507059086f040642015f01cbc312405c5015f84b88003c05870d210d4082314016202c30700834843502015f069086a04072e0d210d40815fc1a42058b0700803041a4205ff069080a3c1c0200c10690818fc1c020d21024f834840eb600c503b381dcc1a421f4507a281d140e32057683b9c6b240ee60d2103c381dec1a420b850cc286e14070a1d8506c280f3c0bae074f0620834841c5218c10c6881e8c1a8a04270dc080d14168a1ca9002083b04096606c102a286b043162007707c286aa4076d074f83a786e041e0205ef023f801fc18820bc906408296400ae09a10f68869641151007f8428833041d520c810740801fc0bcd05ef8da28015c080d05d782eb834840bde07a786208027c065e1cc10ea883c040ea20ea90640875040f4e0633862083a0400ae098102e0816ea0f4f05810564816ca0bdf034502f7811fc1a4207a70690875143f0a0b450660873041f0a0d450568818ca0f4f1cc10ea882b0410a2035107c2835140a8a07a682ebc37440bae07a38df880cbc370105d781a2811fc39821d510223875141582075106a283e14395205d70d5481e8a0baf054502eb41dee0e32077b03c581e4c0af60b9106e881ddc328a068502bb41dde0eee05f3070081d0c128a010f01c1417ce0f0a057683bbc7a14350a074381e78119c0e85057b82bd80304028a1e450f4281a14350a0e4503bb83804079e05f30d00820e4074207d9009881e3c1c72048f03798191437021c450380869143fc20ad883c7c29140bf60c4503d5871140f1e1ca90c5881c0418d107778e68817cc079e05fb062281ddc0f57032f01f941dde388a18b10103829140eee078f81e786e040966078f052280914388a0c4503d3c6aa4395207a38c5880ede042203b703cbc1e5c0f3f1b1103cdc738405c20c0083cbc72a4042103b781db86da20f1f0ac1003d41dde395207010600831a417821bc105344081e091e03f282bdc15ec040e077683c9c2614008a057683c5c11141d0a057683bdc1614030a057781c1815da0f0f0659020b834840f0e0d2102c286614030a038283c3c1e1c1a421a8104c283d240e92050504dc80564108a004505c2832243692092102b881c641e32015683c3c1e0c0f0e077f8f4283a140d0a1a8503bf41e0e370a03850ec2836140eff003701e980e043b020d8102c086604130201810f4083a0407ad04178fc281c641f0a0b850cc286e14070a1d8506c28105c006d07738f2481dcc1a42077f069081e0c1a4207850dc281dea0f070783031081c640f150783869081e0c1a42079306908032c0f1d0793815f81c640f1f03850ec2800cc3a820d410740816043302098102a0865041b020d2103c781c640eef078b03bb41e3e170a0d85019541e0e0f06071903c3c0e0c0f0e078b8d40868840a0e0571000341e1e0af6020683c1c2e14070a1d8506c281dba0eff05850cc281dee0e320777815f80aca0ee7098500c287a141d0a06850d4281dbe0066076b8ea0835041d0205810cc0826040a82194106c080caa0ecf0a8502c1c02dc0b05075b8d9486524165209190194874a41ae21ae10da481b84124204cf022f809c41a32075b03b1c71843dc2075f8de083f043ec209e10fe086d8406f604ea83adc0acc050a1c850c9482324091e0642824fc78641cd20d6902a483864323206190d0c875c4190a074902428662412420f19038c80e0c0cb204cf0d648127c08ff1f81023f81d5e052e075382c086b42093f03d303a3805a408ce0dd105e48127c1e021d5103a7c310403020a09019781d2e091e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x401016441e3e1a42078f00afc057c023e02b3869086a040c421a21078c835c2023f0d210d408047c0566063f03b98047e3502011f0110418fe018a063e8159c748435c202b3018c815c41ae20d21024f86a040442036e824fc047c0ae21cc5024f86b82056702b30690815ac150a092100af8031435c102b382008127a0f1f0319054281e3c0adf0d2102b7817fe1a421ae10792833120adf00a5038c80f120f1f058703c7815ae3502056b02b78124c077e015e82b7c15bc1a420c8502ff866220adf056f008fc3484024205ff0370415be0ade0d2104ac817fc3a31056f82b783484023e0d2102ff838143c4206210690817fc1c4202b30690820040bde00a502f940ace056600c500af40ace3f0a00c502bdc15ec056605830ec88070c0d620ce10e7080b843e490583800883f041cc205e105b083ec43e4902b382c880acc051f1961020083f8410221b6102f08055e1f8200108159c158409c203bb8de08142417821eb10f92415ee0ebe000a808fc2a2436e21f8906b886b84093e0d19008f822440af603bb00dfc03843ec201bf0f3440eee3782032101dd813fe1022001107e08178406ed057b82bd813fc01c21f6100e14047e023e02b302bdc34640af502b3815980c840f821bc107e087d8413c21b6103ad40ace056600cb87f08158205670e0102708278437820fc10c9887b84056600cb0d3040ace08321a00808fc181c0af7075f01dd4181e102200e1030380042093f02c9024f83c940ee5056f83928057c018a0d21068c86b820ad71a2101108161c06df063f03b9c03041a421a8103b9838041a421a8101b7838041a421a810e4c8326402320499044c834a402921b1901cd80efc12421dd102b540dbe0be61b2502448321406de198883b9c6314013206210d1080dbc1ae1078f822480b0c000605ff838c83c6402bf00c1069086a0402be1a8102ff81e3c1c020d2103e881dcc0ade0d210d4082c940e0a07710024822241c0a1905054486714124202c304e2821840575056f82b7815ec1242011f0159833141c4a0156808fc74943a320e0100608047c02af02b3009280acc324a081903348055a023f1f5907ac81f140586011f0d62415be0ade028e83b9c1dcc3502022100a48122411121c2104a4830843a42026b07c88160c149202e283b9c1dcc1a4203a30700803041242060f00a98099c072e027f80e287b14090a027f027bc0e443e6204f702bbc7cc400fd04f78293804cc0ac204f705b0409fe359202c480a9c126411320d290f8c80b1c178202e10e0086f0439c202010e3080f0419c20a0100cd80f7a0c1f1f5907ac8749436b21d590ecc879640c1d03a3809086c64190a095901d1802dc07821fc10de083f04326207c10f708054a0ee70925059283814320a077283c7c1e3c04fe0e01069086a040aee0d21029b86a04016e00130087c348435020121049080882002703c10fe086f041f820bc103e081d3c1a4209210642817ca0e9f0489044480b5c3a410537829b86a040442048902f9414de0a6e00c1069081d3c072e03a283a7c3714028a05c500e287b14090a03250090809c416e20849009981e6c16c2074f02c883ec437121ba105d08398407420fc100d8879843962066083a7c1d3c0ac105378d708099e0dc2039682bbc72640932089906948052436321f190163824840ad70bc101708700437821ce101008718407820ce105008066c0ad5027f8e9286d643cb205f38700803041a421a8102f9834843502027f062486a040aee0d21013380b8e1a421a81051087484372202e28133c099c1a3203968133c6b840ae200c501d1c348436320c850702878841c421ae101d1809c4076f03b703afc0c840ebe07c081dbc01ac05770133015d81e6e0f360ce082bbc2c64016e03c10fe086f041f820bc10c9881f043dc2057700a9c348435020a210d708031416e2027100a9834940182052505a0415de12421d210dc880b5a04ff0889070282a2406df0f1903b9c2484072d05f38fac83d643ab21d9904a4825643a320f1902b88248404e2060f84248183a0f1f063f03c7817cc0ee6036f070041dce124207730024876640566192483b9c1dcc04fe070502bb82a2204ff027f015980edc0cd20576813fc6d643a3205778700803040aee027f0ce280b0c1389027f813f80b0c0f8a015682bbc15dc1c0200c1013387d641eb2011f84308047a0aef0925044286a24010a0199078286c14160a03050e8281414338a0de10430815dc0a6e0e0104628004c0f1e010f02f9c34840be5010f849080dbc021e06c3020081eca0d870561027086f0411c200e10fb0810040d8607b78eb087642021f016906908043c0f1f00c10ee283714024a02b28087c17cc1c0200c1008781e3c0f6e05d1029881eec1c0200c10344802143e0a0de10d548342409520be9036d41eee05660bc50f12837840a8507b78de0813840ac20de103d9c1ecc03861d91067081ac439c202e10dd041ece01c200110de083f04078205e101bd41e3e1bc207af83d7816440a120bc1007087d84374201c30f5841ebe378204e102b081ebc36c2078e83d7c0adc16c2078f82f0833841f821ce1000880b843b220383835886e82021f1f5907ac8047e1bc2011f072c417ce1c0a057b86908048412b203a3869080f140bde03a281b7c7264193202b30712414de0c4a1fe10ee48372438f20bb9009b814dc3ec2098902f083384378203a107e0873843dd203c10d12803e400221e61017087ec437421fa107d881ac411f207610560836840b42070101b78027c01460a2500e4807043d8207b90ddc80b4400420bf902bd80d043a820a5906a083a040b0209a10cc0826040a8207a90ca0836040c8203030402812be188209c10004800143d8204ae82bdc32043c12022503d0815ec38821e41007bc0d0401ee0c410ee0865040b0219810e128760400820c250212415ee34a2015101b3c268416a1036f832c82a8406de0367000381d041542027b85b086d841dc20a1101af40dbe34c202470412800920aef0577006081e8c1a42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3290e90874a43692034906628672437ca0765041dc1ffc0ac219610db087d84106f1bc10419c058412c1081f868a81714064a0515011081b84001603210de0803243fb21e890fb08645416c20ed903484056e042205238db48148c3621082b848a807940a4e1b6105b08045410560817840b8056c103e07da840bc149c36c1082b86b0820ac0fb70007028381f6a1057000b03e0820aa0acf016f02b38205c105f05270db082d84105e01bb04b881f6a105f1f3100058207c12e207c106b0820ae1f8209e10fe081b4a102f052705b080f640a761f310f0a838540c2a1a1503d08279410ca08170277c0d0409de07fb82a081fec16a104ef802387104128206410ee0865040b02198107788285409dd0817840b8025e188203410152866940b0206c101c0877041b8205a7010a8025a102f0197060a8208e08ca1c150f524086e082a081502a4836e4002a1f450ff28086c06821e490f988002c1fca07e5019081f043aa21bc107e087e0435821f6104f087f040b0206c10db082d843b820dc1041182244029e0d3904f28205a104f04df02a187fa41fd207e9010d87cc40016032103e086f041f821f6104f087f0436c20b6102978208e103e0d6103694207e0b221e4903008002c064207c10de083f043d1209e10348815843d220ae10d0881f9e350207e7070086a0436521949059486dc4123203290e90874a43692034906628672437ca076500fb87d8436c204eb03ffc138437821f6105b08065c07b20be502328219413ca07a103ff8206e06821d4106a08015c0b02198104e081504328208178023819020fff07ff01f286a9419e209a505cc8202e134207a483ffc3204394a053703ff831040682080b0409c31040eca0f310f5280a94334a0581036080e043b820dc10407c169c012f1e4100a08710410b200968405c7a943f320f990cd28201e0f3206c106e041ffe054a07a503fdc160413420df105cc813be3de21de483f3c002c0642083903e081184378203a107e0808040a120bc10f38817443d121f610590837940bca1bd904f0867943f820c61028381f9c350204ef0d40816440ff61b6105b083ae407b207ff040387994032e0c410c728239401ca0e6504f2811940fa61ea48403c201c101604eb06f4826e403ca01970eec81194018205910ee88203c120201c90e7486b62101f00610f5880d0c16821fa90fc8834240d42080f062087e043342058104d080e04174a004102d281362101f1cc1042886b6408a20ce88405c36e409d508078cdc813aa0fff065903a082a8414220ee1001081fce0eca01e483fdc722419121c710638811c415021c21043880a0418ca056103b2813443ba209610f5881fec0b221dd1003087ac40a5207f306208030406820d210d40816443dca0bf907708384415421eb9025082d0438a20343018482ce4194a046503ff8200e188203810772801040b8200650f6081b920fff05810d7287e0418720ae502a080b9409b20fa50047873043aa20d5103a8873940aa207ff00028074419ca0af100fc8007c0f5209a100b241ffe138205c1032080104328219810ec041fee07b207f383f981fde018202a10dd883844154204e5025082d020fe70be10010413be160207e9027741f9e1fa20819027741f5e31ca08e50072864640b721f6502228150c0fae021b80dd814ec0a4e1b6103edc04dc15c21a110285c6a040a161a8103ed804bc35021c890644871c418e20a81043880a041fa20b01010d804dc350204d10632802ac02c203c104b08310406821a8105f086d9400420ca505fc811940fce005380298013e068202a50cd2816040d821dc106e08013a00a7053700298191e190207ef87d286a94134907e782e0827040c821dc10ca0863c40b02198104c080ac4054a0d410ec0813c40a6e0c8100208007c06a21b510fa883d9434a107db8097811c20a1707d100978722419121c710638811c415020871014083f441602050b010dc1d9418c9050b8d40831941c0206810d40804cc0ac204d1005386f040642009100b087c443dd21c61078880f0418020961073083ae4000e0be10db283f0400420ca50008811940ec21b010d0082e440a160e39010d81f6c0fce068106208750414b20d410740816041342198104c080ac416ca1e8106c081fbc01821f91003282d041aca1e110f5c838420fdf1c81002087d4436a20c510d2841f9e19020fa50d5281f9c0d02035103f780d441f4a1aa50ea88191c04a107ef8d52819443aa21c8103f5c1d4c3f0107e784808104406ca1d650f5c81f2c1aca07e3833281f7e0b0202a483edc159432ca096502c0826841e720a5900b2832043902035107d286a940ca2025083ebc792400161e65019086f043ec20b210db082d84032e0eb901ec8399408ca07cb03e9c0a940f4a058104d081994174a1a65053281f3e3d7206a1070841f2e08ca026481e3c0f1c0f8f0465030740f1e002603c683e1c11940f7f086504d2417ce0cb20c650724829240be6008b8232829240b07086502c181eec0116060f8340839240162060f03ddc31043a820e8102c082604054a0d810361c26943f4a05a50032801020c1f060f0009c099c0a6f0aa501cbc72943f490267864080e4c1f4a09a48307c0a940f4a19a50dd281604134206c104c086b4401520ba5076080e94390200810dc083c0437921f010ed283694190218d10620873043aa20ac1039481694097204d88045c2694078f04810cd281b041d8203c682c1c06940d4a058301d1c3104034a06a500204160e0b060c4101d1831043d4a0ea5035286a94154a008a81d1c0104054a02e382c080e020b071ca50207417ce194a056b0d4086a840bdf009301b7c7e0435820581036087504093f1ad10760818fe0d020e49031f81dce01021b81078086fc437920c80831fc7204045f06d10117415ae0ad60a31025281e3e01820741070881be43c2208a505a0415ae004202a10708815ac058700c10708812841541056b859c82d040612034280afc057c06320a8502b78161c0ad60449016181e3c023f) (ReplayFast.packedGroup 6 0x6a1007786ec43ff200fe8081c001c01821a81008186e8417820ba10de080e8407821da103d88039c018203410d4083684158205a1007787e043342058104d0875043b8201a1064087a841d4206a107d082a840c8204a1069c831941682002104318229c116703d903d08219432aa04ee8453c1394376100c78063803043502010303a0838440d421e11063282d043f221f410453822be158205a10455c330418821f810cd0816041342038104aa8010436a205a502124229e35421f2101508229c37420bc105d086f0407421b090f7480f0404d21da1007c800843f52085f01b280c240db108a78005803a4064207c10de083f043ce205d10db4824c433ca1fc101088228e10be0020844fc055411370ca50d4083194112f04650443c221c11270c4101a08014c138205c1032087704328205810cc080a943b02088f84d28222e0b4a00408443c79043e521c4102a0837040b0206c10ea086694110709a5029b83e941901087f83e881d94109d087b86e4820fc0fa20765010d421ae10d608778d52821ce154a0c808435c75041a820e8102c086604130205410ca0836040746086b0437c1f440085086b82578219e1b92083e8257c2c04109f06d30d408213c17821e550f388174436d209310590837941802068101a086a043c921f31000583f4418ca07c1023083f04040219e50fe083184095e086381a086a0402f21f21001086a841a720ac102d0833043f021ac102c081b043b820dc10320879043e5209e50e20412be095e068101a086a043b621d1503b28218c0f9f0fb10ee84218e00f200610fd086a841b420ac102d0833043f0219a1033b8160413420e39049c8072435a202090ee08068410c61a810d50801441b420ac102d0824e403920a250fc0866840b0209a1009c806840ef207cf07504218e003e0ea10dca83e84001209c10320412be042204af042fc03040b220e7907bc82be40e820e110184878443f520c310fd081b62095f0e55001082fe40fee1aa106d082b040b420cc10fc0808a4358205810cc081b0435a2020901c08770418520dc1000f8190412820429032a812ba109f1bc10190871840782000b00dd83f44000e1a8106328213c107f0c010730820fc1c020bc100fb420fe1f8207e1000882042109f0e0101a0876c4109e002105fc820fc1c021a010600839841f82001103f081d82107f1a81035886e8410ca09e503d082e8401fe03a1041f81ec40fee1aa08427c34e434020b9104f281e8410b6081b0dcc832040c8200ff01a886a943b820cc102c081d440b6506d381ec836441f6206d30d40879243e620fd106328219413ca07a102778025c0ba6084f0f8a869543bc906d38dd082f041cc21bc107e080c84002204fb03b04205e06620791066880f441f22056102708278431c2025f0de083f0404021aa1069882c840f821ee107b0818c415420741010b8087c00a20031006783f4418ca07db83b2829241c92052b8295803ee0d020c41052a8095438aa0c55022a8215400aa046500c083b040b0206c101c086b04334a1cc1003b87e943f2a00408295c14ac10a7068106208639411ca00e507ca81e541cca1f15023280a940f4a19a502c0826840d821ad1033282e941d82085303ffc1a0409021b810dca82e54072908538e40867c401021d950299c76941e01052b82958310439820cc1040a813041882034102998056e08ca082b06ca8165402b61fa50152816043a8206650640866541329015b80ca832043a820581015281efa0a5703a504c086e940f861e950299c3a540d2a1a9502b3c348435020ac102b3820ae1882046503dd820ac0c8f064701afc11940a6d082b815286e940b02098101c080e9400e50567865282f94152a0571038c8248404370d210d408028c052a08f90e4a86a8411920f85012283254104f046503dd80f1c38ca040103ebc3104043207d70413805a43832055706208086c0ace044904158224406d21be9029386d8416c21e7900f086e2406be1be5029386d8416c201e10dc4812540a66000b008a81f041f82052a81afc0d7c0016032103e086f041f820b210fe08141c0675035f81af814ec365209190194835c43692034900ad86d843ec20989067086f0407421ce10e3080f041df207b10fd880d040f4209e504328214c07b21b9903ff800840fee08c9007d4056e06c2015b01a082d843ec20989067086f0407421ce10e3080f040f621fb1001082fe40fee08c903d08279410ca00fb841f803ea02b703d9042bc1e8413ca085681afc001c00d2050701af420ae1056015b03ed83804102e1e190734875a43a9206190eb881d240f4209e5043281b4c10b707a1042bc219410a704ef044a8213e0f42086504278174e1de20b9902c0826843b820b5102e94213e0f320cf101f28212e0a820dc102c081b043a8219a50423c320410870aa5004a87c520da703d90dcc82d843ec2098902f083384378203a107e08738438c203c1077c81ec400221fb10f3487f843b6200ff0369820fe158205a105128330403821aa506408023c3a820c2502128207e0b021c248369c1aa40fee002101b081ffe188200c101a0834e40c821dc10ca081604330205410ec081e640bf205c1037c8010419421c5105a041f6e0fb60e010060839a41e2a1d7103ff803040b220b6104c480e8403621a25001281c541962191483ffc35840ffe00c1006487f6416420579036941ffe378203c1001080d8436c20989067080e8439c201b10d1282de43f6206d3836980d8e0182059101b1864520da70ed90d8a870c409ca0aa083edc149c36c20b6106b081f6c0016032103e086f041f820b2104f087f040a0e06d280adc7da41ed20f7100ad813ce1a421a8102798142e1a421a810281820ee1a42050f00a1c3484350201430d40804fc3502083b00b38142a10771b290ca482ca4123203290e90874a43692034906628672437ca0765041d82c541fc2056103ff420ee0802083a8279c792401d203150e8a813cc01821a8102c88207c0fcf1a8103f38180436521949059486dc41232))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6810152866940b0206c10ea086b441d820c810e4083aa40415090782ea867543b2908fb847d823fe1f4a1a4904d2423ee049208fb069086a040cb20249047b827540c32030506ac80a043b0a08ff0481c34843b0a0f190194423fe124202da847dc0ca411ef0681062083aa403aa08f3802080e043b0205810cc0806043d0203fb0477c3c0409021c8080a1c7b541c321b0501ac82a040f0a1b850f4282ca41d2a0f1904908050c11c70c41074081eec130202490e24816ea02870c8105f883b543e1202db00db822ae00d608b700cd4095e1e920749028280564170a0c890da481b5412420f1902328095c114f0c4101a087e641f32088f83cc808ee0a820dc102c081b043a8219a501334095e0cb202da8125c67c43d420c810ea0835040b02198100c0815043d02024b012dc310406821f9907cc823c204971c81030481b4437010253821386a8413420dd105c08634435aa0031012980d0407021d8102c0866041e520a710f408272432820ad5000f8190433e20fa102194094e08721bf903bc421ae1f22026b07e8821ac02171a810f248180400160113019081f0402e20c650de083f0439c20bc10f38814c412620b210fe0839c41542001b035086a84048e02d305608774400c21a7103588090c160202cf0085829c405c603a28435c07cc18ca1a8104358198e000e0c0105e086f0410ff1c61043dc0f04042d086b8435821ec35020b01043f81d94113f1a81058086a04113e01cf862086a04039e1a8105e880f440cc601038d5087e84046e010301298092c04b61a8106328095c188200c103508784416821f910488808ec3502088f0232832940b221dd105e086f04340a0a05060282d5204770dd1011d8229c188208ab0e608314431a2004101c0876040b02198100c087a0437020481000f4229e1aa2075100158010436a20c5102d28710411d7042505a88268412a9025787088095a0207024b063286a04020600c1047586a043f221a31044781194194908eb847582d0438a20c410d408223c0082046501c083604194a058104c082ce43f020e8100288320410a2035106604040e1ba2023b00e58040c11370c410d40863041c520041002880e0416720581065280a9406bd01038e608214400a20b3906528040a039f01cf0700831043502089b0331c2b040b42023f05608168419821f810d60816040d821d410d6883b041902001f0440812040cc5089b844d808de350202d500aa8329418ca023700918223c190200650ea081f7c3f49089b811586a84005e089b0109c380418821a81010986a04044e0051059c83294114e1a810632823ae350208eb02c08750435a20c81000f8220402460481023283c04194a0ec1059c81b0400a21ac101134229e18ca01038232808de0a6e02a5011b866920427021300208314419820851002882ce4194a0c650d00811941722088f86208223c0247088107d282694054a19a502c081b040245088f8640875041d02058104c080a941b02088e844dc226c188200c100f3801043f22010300ff4226e1722089b00f14073e3ea21f01004083c0403021951076081604134206c10ea080e041ea201510d608669401de1aa100e78220e350202d500aa8329411060c6480e7c073c188208a7062082e44022601ef00208226e18a201c10ea84229e03ce0c81008180102039f08d7062080d44039e010381a887b043aa108d7864082e44022601cb00208089c11ad089f87c881e44113e010305c883744114e1a810f5c8226c35020143046dc3104350208db0d408089c31820051016882ce4194a0c650e6a8238c11d71a810fc080a94044e0051059c8329408ca08e7803287e9211c705810772877040dca0e010d0080d040f820fc10fe08008417f208df85208190211b7011300e5801040702058101528111c11af0051059c83294119f035f06324050e3f0219a102c08268435a21a29009c80e041dca01a100a18310401820529008980b64119e08d38d4081144346200510652821441c5204d5046c4233e16821c5100208233a02871aa106d082b040b42014303408310401821a8104658233e31821a810632833540b8206e48465c010438a20c2505a0878a41d421a310f64867c4194a0e29026a81de438521c8080a1c7b8418c20fc10100827843f82046102b0802dc0016014300bd4226e17a20113044d8213e0d020c41006086a043f0203a502c08260435a2013901c086e943902084f0d4081144346200510652821441c5204d50e1481de2109f0b410e28801043182084f01af8231e35020c648427c3294167200510428870a431aa0778844dc111c00a20b39044d4229e114e1a8105e883194109e08c3846180a8e378202a28461c380417820b210dd08042c340206a103e0838441f821fc1005b4213e0016032103e086f041f821e550f388174436d209310590867943f8200b704278228e1c2200e902aa81a8402160863003c808441dc208a28453c229c01cf000b0073822de08c2020106304039e01821a8102c88002c0642083903e083194378203a107e081424178200d5059086f643eaa0f550fe083014016e07410708822fc3c220b410fa0877443d6208bb06aa8329411aa035f002882144088702a50dd28160413021d4101d283204154a04428081c040c3502059100738229c35020591000580c84107207c1023083194378203a107e08080401aa0b210faa83d543f820c610602802dc0e8208b7045fc03040eaa1b5505a0422de350208b7045dc03040e820b5507088784412220354845bc225c194900e780738229e015604e101e08060c016e01438ff087724028500e7800580c840f820461063286f041f820201028482f040ba21d550590867943f820c61005b80b9c3ba208b3006086a04094208a105a080284112e0ca5051882ce400420309067c8342211670aa1006dc355401b5010385e8802cc109e00c780758031c02061a810005803a40aaa032103e08319437820fc10f2a86da416420de50fe08218c04220f79001082fe41166007903fb8042c3542) (ReplayFast.packedGroup 6 0x9a10612801d41ea20ba504aa810943f6a025107da83362129f0db504a74267e0802093484cdc10540f6a1bb5000a82ed4076a0cc10fc086684358203a502c0826840d8209810d68876d403420ec10dd28266c33e20fc907644266e390205cf06da87e943e2a05b50cda831e2045f18e5047283e540f2a1f150152866940b0206c10d6883b040d02022f01f34265e14aa02550e2a83154136a01b5022a87ad400aa01810760828240b0206c104c080e04358219a506048730400ee00410f688264e05fe1dc102c08263e18821f81003b873040082098b8fca825fe10ca1f148125c3ad40d6a0b850da481b54356a071902328229c0eca024b04b3c0d04182a0615055a80ad41c2a1cb50f0a8119411c60c810f5083e9412ce0c41047b825fc13070c4104c18243c11d509838e248010407020d8104c18261e07021d8106c08160433020981053880a9413920e8107528729419021ea102194260e0b02098100d4806041d02040a84bfc30941257004104954259e0492006504b3825ee1b82023b036083744334a097781c980e5c1901096781338259c12d70c4101a0830941f42096b04b7c25bc18820341011d8099c1a8207bb0cc086924328202770320825ce196a00f284b7c72940c921fa484b5c013c054a058101c08250e3b8208df846f8010212cf096704adc13643d4a0ba504054259e054a05810ee080bfc14820641025a862d43881024b81258252e18820341012b81a0418820341048f81a041882034104a58257e12be0c410f9a83cd412ce068101a08119412b6068101248238c12260267064080a94334a0ea902c081b0435a20ec104774256e346a0a3501248238c04ce0c8103d2866941d5209a10360806841d82095a84b3c3a54352a020b01248016c19020fa5075487c543a6a04ab02c086b443b8209670171c1a041d2a1a950e404259e05fe0481060483c0413020a0884afc1a040682095f062080d0412ce0681062080d0405c60681062080d0412860c41047b832043a820d410740816043302098102a0865041b0200410e248010a12871f9907cc81cd4366a094300c083ca41de205410478818241e020ea9056a80fde10ca0ab103d0827c2128705810ea086b4419021c8107d283aa409020f0104a140b8e0baa19d5029a86a54122604650e24804d405c5096782ca838d40d2a046504b381a043a821ad10640872041f4a0ea9024080cd41e0203f684b3c160418720865019a4257e346a0a35031a820d41d2a04650471832041d5201d504af8258e18820635041a8010212bf038102c08060414e2095b819c8255e1aa20f0084a5c22d4016a008104a58254e18821f35079a809640492093302c0875043b820c8107d280fec1d820a09036082604334a0c090f8a8253e3a6a02fe84a5c050c1882034104a3823dc19021d41074081604130205410499836043892036a84a3c7e640e6a1b350499816043a820c8107d283aa407f609438ca882684173209f080a1c1654166a069500a1824ce03020f2901fd83c043e020ad480a1c11940b021d41064083e9407f6033501fbc2e9413421950848fc247c1882034101fb8310406820fc900a1829c40342058104d08750432a2093280a1c3a84145200310f1a87b24345209c902c08660403020d410499c0fec190103f781fb81a041882034104998310419021d4106a083a040b02198104c0829c4384a054104e4865041b020433069a8219404b6014301b3c7124070f024102124050e0082024904898010a12670fa5049981a040492091300a183104054a05410f8a874d4126e0a7102a083a841a6a0140849bc1d440281014382c086b443902048101f986544028509338499824dc1257038102c0824aa126f0937062080e1c06ce1d4101c08320405e208eb86208010411d6093f86208010401ef00470120803da11d70241047540d9e0b020181053880fcc03520d510750424de0daa0465049b812040c120d51012d80d9c1277068101a08296402ca01a105d28320418f20fa5051a813640baa1c80849bc0fcc03021951050481604134209810d148068418120433069a8096a126705d50cea814d4126609138d4a811940d02034102ea86754326a0935009a830e412260ba48499c3364389202e3802080b8c187103f78f1a838d407ee0a2902a8831e207ef0a7100d08160413421d410d688654407ee0c80848fc68d4146a0635041a83a541452046505388247c125f068101a0868d4146a02350e1a830d414520a7100d08244e0b0209a10ea081e9404cd091f82c0871240492038100204095e086a06a107d08309404ae0d210d408247c18820d210d4087b541c321b0501ac82a040f0a1b85041a87a1416520e95078c8248408ca08e3064083e941226092384d281e94028709a107a88249a12270659012482a8400820b2106d880e0437820fc102c080c8438c21a91079c801ac04a2018b044087c241da9091f848f8244c1f4a0681062080d0402860c4101a083484350209850fcc83e64006a0f4903a48141402b2004505c2832243692088f049083c640cb20aa10590836c437820fc10190871843522006b00c587c243faa0da104408034404a20fd5036081f5202870143062080d041246092b879c8249e179202508491c160407021dc100208190404920a4104854050e0baa19d50eca830e4174a058104d080e040f4a00410124823fa12270c810740826041b0209170da48238c17c9091786208245c1a421a8107a481d240a0a015905c28322412420c4106908244c0cb20249002082e141e3202da848bc0104122d0257869086a0404ae0d210d408050c1a421a81048fc0b5408ca1bd505ea8329407aa1dd505f287de41baa0a95049080b6c123708ab047dc0afc0335014380a1823ec18820c8100438245e0492091384538238c352a0277862080d04190202770487c0e041b02058104c080a941d020266813bc09dc1217005700278099a04ef0d4100208660414820276847dc3e9411f60907834080d040f4a19a504d081b04174a0ec101fd8241c0417)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x681070a872d40c2a1ef50f128289c156a0287031882924071e03810ec083604084e05810cc08260403020ef5049487a0432820e81014b80c0c3ba206810fd0828bc0d020d21026881bd4372a056102148138435ea1bc1051981a040c620a4901c780e041f521d8106c0816041342198104c08060408721e8104e483a04052e02d901c986e04146e0a3b85c88634414760a3f870081644340203210de08142436d21eb10d548084214770e55057a428de190203fb025f428ce16421eb903a0428be0ee61c808513c14a40c620a4901c780e043b020d8102c086604130201810f4083a04052e0f010513828ae0d0204d1020f87202144f0a1f02708278431c21bc107e08080416421ee107b08085c0a560a2385c88058e02c60e00850fc158417a21c8101198101a120f1fd1003580b6c120e0a1b8590836c403171bc107e080c8438c21a9100358062a120f0321041c81f0408c207410de080e841f8202010f5c82f0436d21e890fb080bd413c21fc106308085c043e090702c88061c142705610ee8869c414260a17870083ec434020191037580c821427021105088283e04321cf480c3c2244030e1b6100c883b840d4d09078e44871c418e20281058080144071e06310e2482924120e0a0385018282e35520cf501088281e36d21c690de083f0406421a91003581242140702a107bc80082120f0fa901298092e0d02034106908092c0a570d210d40814ac13c7068104f18279e1a421a8104878279c0d020907034080d0412ce09f30413c34843502082704fdc6a0413f609ff869086a04354208c9078c83e1213f70ac104158329413ef0d2104fb834841e3204f5054a427de35c218f505f24209e0ace0295047c87254354208c907c280914192a0571038c82484104d09f3847a8675401ea1f750d4a823be1a420e4903dd8004c054a19a50dd2816040d8209810cb28199407020f75076080e94087e08ef04f7c7294072a09eb8cca86b543982088b86a886e0211df056501ca81dd400ca1b748483c11240ade09070447c223c11de0c4104d28222c188202670fd2874d400ad08ef8152866940b0206c10ea086b441d820c8101fd82dd411dd09e78f6a82a04370a1e850594870d41d2a0f19049081c6411c60c810f50823cc137e02b484f1c1d94071e056f04b380e043b020d8104838252e0b02198104c08252c111f1a9504ba8238c3d420c8084a5c06043d020e810640819443d420b750e1a823ba0a5702d5023286f5417aa0ca5074a86a54192a0be5054a81c641242052b03b280e3c12ce094b0149c36043d420c8104c083a020a57052b0495c310406ea19b50f50832043a820a5906a08015c0b0209a10cc080a940a821d75053a865043e2a092b02e1c170c0b4e0c2506ba867043c8205748495c74d41b69052b8295823ce0892090784a58248e356a1c350cba825d4192a04650471832041f4a09230340831041d520907047f87124049208f28491c248c18821c490124824aa0a57096704dfc2b040d020c4104df831040682052b04ebc05d41cea1f9907cc83ad40d6a1eb5036a8119413ae0681014987294111d02938fd280a94334a1ba502c081b0413021d410d6883b04074a0c810e60863443702029284ebc1fbc13ae09df86e88130404ce0cc101d282604374909d7818d80a92137f1e7504cb808be1882022f034083104137e0c4101a0839d43f320f9904eb8276e09820cc104034275e13a61d4106408275c100f08070d604275e03821cc084e9c16040a82079884dfc266c0d020c4101a0826fc0d020c4101a0828d43c6a09aa84dfc26fc13970341033a869d4135509bf84df81a04068209a7062080d041356055f821a82cd40abe09cb04e7c0a9412fd09cb82c08750435a20c8104e381a0404661c810cf883f24010203390dc08068431a209a10cd087302138f0ec103608669412fd055f82af873043f0205810ea086b44190209c38340831d4032a1cc10d6081b041d8202330e4080204370109a78d1a818d400e6097f04d387e043342058104d0826bc03420c250160878a2134f1cc1003b8157e0d020c4101a087e54032a055f06408010412c61d41052c83504086a1e3502c082684330201810538829d43d020db502e78720433e20fc9019c426fe3d4204c1066086684134201a1063c83b24086a1a3504d5c31041356046504158392410ee1d41074081604130202a502a0836040f3e09bf06ac80daa137f09bf0690824fc134d09bf818280daa0f3f0401049a824fe188208650f5280194008202c1049f426ae13560073862080a94374a058104c087504070203a5043b801ca135709ab0457c0e04115e055f81c0836040b0209810fc083a0410ee0c81026083302115f0581055287e043982019504bf426ae13560d210457805be02de055f0620801dc398200410c6080f2c1901055f8fc086b040b0206c106e082194008e1f15007f80904135d016f843b826de3a820d4102c0866040a8219410021422be060a0d590ec280ca4115e09bb820081f5e0fae065904dd8155e0aae09b700b781d94122909b782a1820ec3e62000b019081f0437820fc10fb082c8413c21b6105b08141c0e8209b7050882244029d09bb813a87da41ed20f7102f486fa40a8609bb02af811240f3e050b8ee480fa40a15079f83cf8084213771f3103f9820620faf07d70d0c866e438ea054304dd820ee0376053b028d87f843b92083a84ddc7cc40016032103e086f041f821f6105908278436c20b610283814bc136f0561028d868443b621dc901f4813ca115f093507248263c0b021d4104a880824190209b3043287c54135e0cd500ca831d4184a024104578710413f21ff1023a426ce1b8206c1043286b043e2a007704d7c31043a820381064083354008109ab86e883e94354a04c10f8a833043f021ac102c081b043b6a1dc106e0826ac0c970bc90f508130404a2064a84d5c267c188209a3069080c141ab209a78ec280ca40fae093484cfc267c1347094f062086a943d4204c10f8a8330410ea1f810cd0801040b02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64f057581a043d0a06850e4042bae15d6068106868143439010aeb857582bde0d020b2901948720215d70aeb0577c1a041c3206190e4042bae15d6068101ac8356439010aeb857581a04360a03050e4042bae15d60af3834083484370a1d850e4042bae0e320aeb034081e14328a1c808575c2bac0d020af304ea82bba15e71c810f6a82bbe0802196101b082d84029e0fc103e08002c08020b61009980ada15d704010db042b9e0cb21be5056fc3924149200df85258037c19021d4106a081604330201810f4080a5c37020f01056f82b8e121a010d01e481a0408b201f10e4086b443d0205810cc0806041a82040a856fc2b3c00470c810011811de18820c810ea08296408ee058104d080964054a0a75056dc36d43e29002382d2811da01bf0fa5006f82b5e15ae0ad381c0876041b020ad3034087604084e198100f88008a15a705810cc082604010201810f4083a040b9705cb06408203e0c9204590dc042b5e071e0ad7004a82194101d0ad78620816dc19020fa5056b8203e188200970f8a8192434920c810ea0835041d0205810cc0826040a82194106c08203a15af0875056b81a041882018102a080fec0b9e1c810f40813c4330209810ec0863c400820303056942b5e0b021ad101c0877040082030302e58282413020c090569c169c33821c40806fc037c159f0465055dc2aec159702a50cd2816040d82038106e082b0e15860ac781a080a94334a0581036080e043b820dc1019942b0e01360abf84e08013a157708ff04bb82ade3a820e8102c0826040a820d8101b54037e01be0ab3862080e041f521d8102c082684330202a502a0829d43282094f0f8a4037e01be058f82c780a943e2a0c4102778090400821d35002b8101c0955058f82c08163a01bf026f062080604054a05410f8a8037c155f0c41052c8015c13421d35053a836d201bf063f0153c059409e209a104c0829d431e2094e8137c6e6414f7058102cd421ae13ee086b0df2417ce39121a2105108322404421c7106388122408e2088905408708410e209490140830843a420cd101e88158409c21d3104f08783431c21bc101d083f0439c2020102e882c841c1a1ee1030683d840be609e38d408055418ca0ca50435c3924011505f382f98205e1a421a810e448688414420c890e388052418e20489023882a0410e202810e908205c3502086b0d408278c35020449053d80b2e1c0202cb0700809bc154202a70d408164401be08c505314037e1f2200df0005429ee14f61a81019f813440cc60ca5079882a8c35020f9100d782aae3fc21db10553c772407d20dc901c8813ca035f01af00bd42a8e35020c650232829240eca060e853dc18041e620f910632829ec153f04e1012f82a6e3782061a853dc1584350204d1053d82a5e36ca0a7f87008003414fe0a93870081644151703210d028281415150a7f853f82a3e1c0205910d0687f04141a03a107e0873843eaa07c1010682a2e34020c0500068303214ff0a7f0543c1644381a1ee101d083f043eaa0f550541c301418190a7f8de082c84042d0a7b8652829240f8e01cf81d180e043b020d8102c086604130201810f4083a040c7d09e387e8809ac1f22063104638292413c601cf053bc01ac064207c1023086f041f820201059087f0418c2001b030d4073e03e6066301258296e172202a684f1c0e4c139f1d410740816041302054106c08273a10d70bd1013186a0410d61a8104628278c118e03930ea083a040b02098102a083604149209cf81c780daa13c708c704f181124139e0a49052d86a0416020a670d408073c16010a67801780e8a14b70071052d83804018205910533829ce17821c010de0808041402087e8533c297c35020a670537c03041542074101508728414621a31001082d0414d71fc107e087b8214cf1aa103b28028a14bf0b210ce886f0407421a05050287184078207b106028297c14c70e010d0080c843782040d04064297e001a1dd105aa83ec414621a31001082d0407c21ff50dd84296e097e0a57814381a6a139f01f3033182924097f076504134278e1fa20a4904f186a0403e61aa10331814ac1496001701c7800ac0c6206810e2480924071e0a4901c0876041b02042702c08660413020181053887a0413920e81014b83c0414860681064086f24097d0a4386e882e0414861c81016d867c40d42043284f1c01ac064207c102308278c138f032103e08118437820fc1010082c84146f1fc106308085a13c71bc107e080804194a0b210fe08318408ca001b04f1828dc14970c4105258271c139e0233034083c0437020c75043287c54054a05810d688294e3902041b86d283fd4083509cf814b86b440b0209ce8525c335418ea042700208169414961b81014b86b440b0202410527c0604054a05410f8a8710418ea0a47830486e021497018105048160413021dc1060480c0c00750a37851b8005e3502028101c780e04002e058100c0428de071e09070015c06a4005509078d4080b7c120e0681051b8068e0d02034102ea8675434ea1945030a817d43e1202db00d180e3c0d421ba101c0801840b020c39066c81fd402690a37851b828be0d020a2f0525872d41bea0a468525c292c0d020a4f01c78020c07250a4f8318871240492038f052480e043b020d8102c086604130201810794829c43d0209c907408293c0d4203528527c293c11ee0ad48527c10cc33e21ea10e40808cc19010a4b870a867d4148f1f0900db428be37ea0bf50f7a80fd43bea02db0350871240492038f05178290e18820041056a80e040b020f288517c0e04145205810538428de146e00e386008030417821c0100d386f0404020ab50071428de0c4a0a370f84837d433ea09f505174241e3c92090703128290c0d021f0906fa817d433ea09f5052480e3c084e03810ec0836040da205810cc08260403021e8107408289c39010a43830a828de0d020e150e5a87bd4145f038f052480e043b020d8102c086604130201810f4083a04052e03930dc0812fc144f01f503b94241e120e) (ReplayFast.packedGroup 6 0xb9b81a182c3c17360bb78ca6877640ac10b9b81ff82b6e08ca07bb02328004c0f8e19a5011981b041d8103ff823281eec07fe039781c980e5c04cd03ff864080a94334a0581036086b441d8203fe85c3c7e641f320eb5079a80c9c170e05cb83cc815041b820c0902c081b0413021d410d68876d4334a0a090dc08172c15b60c7504bf42b6e114e0c81023283e9415b50b87832c82dce18820341069086a041cea09850fcc83e640e6a0035075a81ad4071a0f4903a48141413720159042280114366a0f3504a682e1419121b490490815c40e320f190fc682dac118a063105b981d943c2a032705c382d9c16de073f839f80e4c3a820581077880fda170f1fd50f848286c05b60741035087ae4170e0b9b05d9c7924036d0b9b85d1838043702070105cd82e2e19020b91063a86b543402083903e0805c408c203a107e0873840402014d05ec878c43f821e4d06308085c043e06d505c582eae01820bab05d7c030412220e4c85d5c393404c2074085c5c071c17160ba78326869341d12027885c5c3ae41aca066503ef82e2a174701810760816040d821d410cd2806dc00d607c1023083f0404021fc106308085c0daa0b8b864080e4c394a0865075242e1e1ba21a4905c342dce08ca0a4d03fa81b5416e60b8b05cfc2e7c0eca1e150f8487f5409950b9f8f40866041a82076501938785437021f090fea86fc416ce0c8085c5c2e2c1a420b9f03abc2ac413e20f0103ab83bc2173f1fd505c780a5c1e02068103b287854143602db03a081a8417260b9b83408350433021e8100db801ac0f82046107e0808043f820c61010b8280c356a08f305cbc2e5c3a820b9b0ea0835040b0219810794829c413920ad5021942e6e0b020d3502a08096a172f02330cf88720217270c81011980f2439010b8f8d68805940b0209a102a080934389a076501938096c3c2a1b810ff881d4414360b8f00b287a0413421981021c83504190218d10d6a81de2171f0741059c8313217170dd103b282d9c3c2a1fd5050d80b6c0e820b8785bd81f0408c20fc1010087f0418c20a03010b823ce18820341069086a0411e60b8383408310438aa0c55022a87ad410aa00550232806041d820581036080e04334a06c301c7423ce04960d9502ca838d4089a084d06c286a1439121d29034a865d412420f19038c8119411e60b7f8340867c43d420c810ea0829641a82058104d08660403020b650f408720409021b8105ca86e540ee908f3847982cfc39690b7b8035806da16e70b7305bbc1d943c2a0a1b051bc06dc00d607c1023083f0404020a3685b9c1d943c2a1f090fea82d8c16df018105048160413021d41010483024190208f10df887fc400990b6b87c6809ac0eca1e1485afc2d7c064f0681024080204064d0b5f83cc815041812058104c08750435a20a0905af8130e09860b678d2482d8e11020b63034083c0407f604810193c182439020327012d42d8e32a20a0904d08260402a20c090fb8834d411e10b5f8fea87c240c7e1e1485adc10041f190b5383c682d2437ea1b8d05c68663406921d4901fa80e340ae21d8d05a981f441e620b5b057d87a3415820765003b42d6e031a0e490620834840eca010705abc14a4050e025f05ab829bc16421bc1034d82caa16af0d8d023282194131709a5015281e94334a058104d081b043b820ba502c68370406060335002387104196a02e485a9c3cc416a607d700c642d4e1492076505a78041e3d1a0ac1003bc1a041a4209ab0dfa82fd4331a034900cc83a641532098d05a1826ec03190b43872482d0c184a02c1003b8041c18f10b43862082d0c1882009705a980e043b0205810cc0829c40a82194102d3835d41f42033885a9c010410ea097e85a1c2d0c1882004105a9831041b8206c10d608669413161cc085a9c2d4c188209930e9a825fa16a702a50dd28160413021dc101d280bfc3da21cc085a1c0e041f521d8102c08268433021f8101528150414ea19410e6080bfc3da20aff843287c54134a0a0f8232836d216070415040a83a341a92068d02a4865240ae207e5079882c0c141e0aff072482d0c169f03ab0db082d2e32c20b4781438097c0d3d0b4383f283f94351a0b3f83b2826fa141f0a0f059dc6a04080204708507c64341c9207bf0593c29cc138e0b2705378283c14a71fb10e708338407d50b27853f878640a920e190c8c818643432074901b481aa408460b270205c7d8419c20b378de08738438c203c10fd88066c042d0b27859382cbe07d6059101ec82cbc0b220b3702c8821fc15421bc1077087a240d210b37859086744378203a10e30806c413220a8d034883b8412d2091501468219432aa0b0f0e4683234166e068101c780e043b020d8102c086604130201810f4083a04052e0f010205808cc14a50b378f5482cce0f4204ee8597c2c6c07821bc1028480b9a164f03eb0507c1644050e0a6f0590867441b621fb10de080e841f821ce10190813843612048d0d028281438c203c10ed082644111a1b11067080b1c180a0a0f058fc2c7c1c0201e1059382cae0ac20007004682a4a164f1f0d0591c203418010b1f8010828c40e1a0b0c8507c0b5c06d20f0d05778283c16370d610744800840e1a1b608507c283c162f1ae905834283e0b220691050782c4e0b2208690f4882c4c0b221b690f4482c84042206910e0882a82162706910de08264410fe03a10ce84283e1cf20a0f010842bbe3b62034f02c881a4405421ae9057782c3e01820b410d74868c4161700c102c886814140a1c610602877e4361a0b408577c2bbc160f0b39058642bbe061a0309068440fae35d201908211c19a41582042301f5800dc3b02042702078660417021e810577429fe1c021a01060086ba414fd07bf8f4a811940eca1d5101d282604374a07be8581c1f4414920aff8c868193e0d02064f057dc07cc00160aeb819082bac37820b208575c1f0408c20fc1010087f0418c2001a8327c150c1e62055703eb820ec116a1d0d0e1a83b543c92000b007780c843f021bc102c087d8435a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f877080642110f0e89009d8175a190706150477824d40a170dc90285431de05aa090304fb82b3c1a420c7701a08348419060341016483724339208870d52821dc3a820373031981604005a1e410f948239c1f9a05a5063f83104068202a50e12814dc3d4a0c810032835041d0200570cc0826041382194106c08190400821f2904168314408490c83878c820041b920545044386a9410ee0aa501b98320c0d020d210dc280e143b0a020e8641c00b43c821f2906418239e188203410fe681d343c821c4102a0837040b0206c10ea080e04334a087704738010219070fcd0e9c831fe06821c4102a082d440b0209a10ee081f340aea0640863bc31dc18f70d21066283c6407890c7781c8820041e3202c88639c18841ae20921078c81c64031d0c6f873c828c40d2206170f3c8364419ea03008635c316c198a0865060f8319e032203d90631c13bc04820e41039182acc0b1d0c5f861d8316e0b220b210de080c84340a0a0506028380418a70c0d0c88868021877086505e3830ec01820dd106298315e10a20c5704e1c2144138604430f8a4315e0bce044a8629c313c183e0c4a8627c64a416720e110f0882c2c37821f610625c064407b20bca861dc30ec18860c4784df8232218870bd7061fc03043ec209890de080e8436121c6101e087684161e1e11070882ce4146203090010833e406850c3b85eb8307e01821f6104c483384378203a10e708138438c203c1058781ec405c21e110708828c400420c1f061bc078402f203e10550830ce018204e50f0886ec2183f05610268815841802046386908231408c60c0f823281eec072e0631034080a94334a0581036086b441d8203e68231c118c17f70d21005b824840c420a95004682a3a08c7046305fd803041a420591031086b84152a008d03188303c1a42056f05a28306e1a8a0bf68607c303c17e70591028982fcc17821f610ee8806441d12070b82c88142436d21e890f58808440e150c0f8688830441a8a0bf701e2801ac107207c101d083f043eaa1e3107aa82ffe180a0b0d06068098437990bfb8cb082fec17fe086906888304417ce0c0f03188306c1c020a8f001082a4c3782040d0fb082c8414720191077082a841156080d000682a1c183e0c2f845f82a840e820c2b8060830ac01821c3101f082f34086200208615c2d0410620ca105e6808c400410c1f870081644151600c102c881424178208e1029887a243ec200d505908774403221eb101ec82a3c00420d6104b480a841af20c1f0613c03040b22069106bc8655412d202a1055083844094208ab01aa82194014204ef0611c0c040f421e24860fc2a841c220449025080d540142030105fb8216c07990a8b8de082a2a18371f4d05fb830540257006b045580c840f821bc107e087d8416421fc1009580642181f0be50c94807d417ee0cc502058064415261bc1020682c841c020a8f0ee680084001a0ee105438066c15410bff85f382ffc181e06ab820586d8403220591054986f0436d21e89035580842181f0c0f060bc144c182e0591060d82fce378201610d028281417e50c1b82c88142417821b6905908774404221eb1017c87a44151e0e11051880082182f01910fb08304e37820a928607c331401620c030605c1644340a0a05060282c1c180f036f0c944300e3782040d06e642ffe17ca063105ef838040b22040d028482f0436d21f61059087744042201910f5880be43d2205cd070882a8411560c1501b7820343e9a1fc90168873a400421bd901d08683217f7056f038c80a140162192905fbc392406dd0463831281c943fc2046305f5c3484011a0beb05fb838040b2200290006825840bca1acd01d087384339a09cd054142fde0a260e0102c886804107207c101d083f040bca1f5507aa82fce12c20bef86028073418190beb831082f9e3baa00c10ef487b340a0e0b0d059086f04140904638eea82f94152a196107008144c08c60be3806d82f7e3782077a806dc38040b22040d028482f040ba21d550590877443d621a01040681f0408c20ecd0f8483f0404020741055087f0418c200da8231c2e443fa21fc90014800340ef60c1504b086f040bca06cd0d6682f04164203a107e0873843ba20acd016687034341a1ccd066681334319a0061023182f6e0d0218b104668033415b205f9002b8320411020bdb01a883e9404a10bdb879c83d440b0209a10d68865443902008107804118e08c6036f831380dba08c71f4d01b28087c08a202d107a6863a4174d0bd780c880f640b1d0bc785e382aca17a70bd305eb80ffc10ca0ab302c786e640b36058102a08118c007f0c4100c080a940a8204ab078087c540c121d35001f4118e17920c81023142f5e1ba20681062082f5c10ca0bcb0e7886e640e46024105278160435a21dc10171825ae060602330e208282413020c0885ebc11940f76097b05eb80d0412d60bdb04b9c310406820d2104b780a940f4a19a502c0826840d821dc102c6837040c820973017242f6e3c82074d0e2042f5e394a03970152866940b0206c10d6880e043b820ec1014b80bfc1e0202330dc08720431a21ad506d28769417ae031b84ad81364394a0c39018d8320217af05a5002082904369a1a81033282d341dca0d6503728216406990bd385e981a04071e03810ec08109c0b02198105c0806043d0203e685e9c0e3c081d0bc3808c834a413aa1d4d0ee882f0405c21c010de08738404020d4d0d3c83ba438c20f1101e08338414020bc3032c80e3c10fe028703a083ea4084e1bd505d5823cc179f1eb9010f826840e020465063a86b54038e0b6506b283ae4174d0bc3843282efc10ca0bc305e5c13bc04820e410391c31040682072305e3c0e04084e0581063a80a943e2907238020833543e2a02a50027816041482072285e1c0f6403221ae9056786f52177f040f01ff8163c37aa03d901f542eee3ed20de902a686ae437d201b90db88151c36d20ca90d8886f0407421ce101908138438c21da10fd882eec033f006b00cf42eee1032076505cd826fc3271) (ReplayFast.packedGroup 6 0x1d5506814341e04221b690654871a436221bc101d083f0439c203210cd880044352202e10d0087244315a03b1058881ac43d610cff80cd87184381a1ee1063086f0407420fc1010082f043aaa1b6902f28278408c202110035833fc1a071d090d3880ec219ff03b1067dc38043f4205610d0082f841e120960867bc6804095a03088675c69c40d621aa1010886804116e0ceb0700833ce095a1a008675c62b40a021cf5067582cdc37820bc1007082c4419df06b101d8433ae09520f2d069c83e44160208ad02cbc0cdc0c66039303b9c1a040f760773009183204394a1bf10fd286e04054a048102cb4339e11f600c10d40865c434420f19049080afc19c700c100cd83c643bd20cdf80038384219b70b85054c86614370a03850ec2836141997062105108332c19af00c1066b803043e82011b80968046a19af02bf05a04332e05aa0ccb0669c34841e3200ac8665c706401820ccb0667c03041a6200d5009687d043e590ccb8de080c8401221c6105a087e4412221f410663c38043402034785c88104401370d21065d831040c62023b0487801040b4a009b0661c242c1986034106408242c1a8203468661c270434920ac704d2432ee0fc208008535c008417f20c0b80608348433221d11079680dcc1586080104088038400221bc107e0869e41dd206e902f082cb41ac202790de2811e40e5a18e882ddc0f140c1e1b2d042880724100205bb0651c6e94088609810d5280e94398105bb8408816ec180f07bb04d283e94088605370640416ee01c21a690008821dc378203a107e0875040b6203c104d8817840b020501001082cb43f02096905128340410ca082902a28310439820a25055286a9418a20c81022183a043d4a09810032816ea192f0c97060dc18c400050c9786908100410020c9685fbc0cb4016e1a0d0fe080e841f8205e503e082ffe1c02008f8cb08258401270f090d004320e190600930798818c40ade008f0490805de1e32017700db82f1201270093069087614152a04f500468051c0182059105ff834840b220bf70690874b41a220c1b0047c3484152a0801027a803040b22089100468300417820ba1017086f0407421ce10d02828141e2203c104c886c4419c20c05005b86d84181a0b0d00c883a4404c20691073c87a44379a013b86888084217ef0bef0fc282d141a8a03bb06908058417ee036f87f08258217ef0bf7040042ffe0ade0c0105f782f041a220c110de086814140a0f1105ff4051e150a01468049c24841e32071900d78658401260193870080afc18020bef05e087004034e19910de0808040642009100b087c441e2203c105008064c042d0093821686a5401260e4901b78083e041e06af82c88344418020ba1017080e8439c209910d88833840d5d036f81b782cce1666016104b083a2402750b338de087d841d121b6081b7c344406de1f4c8049c06dc18290c83819486b8417ca09210046863d4190600930599838040b22008f06038328c0b220e49060581ace378206b28651c331419460e0106988755436d21f6105908084403221e910e84829ac1672074107088066c1a5a1c0d065d832fe07421bd8865dc344419d10a6b8535828c40e820e11065d81d041c220a910148824b4025a0cbf045bc38040182052d0c9686804168208b6865fc380434020e2d041c80e840fb10cbb80cd824b4381a012d01d0813a43eaa1e2c8651c6f0438c203c100cd8085c33a20db10fd880e841f821ce1058486a4436220ce10e4881244042201910f488742408e7030d059bc3804018203210e308680419220b408603c301c166e06110d54811cc0b221a05050280f04180a0021051882c3208e71bc1049882c8408e60a6b8010818fc14d50473851881d041c220291014142cde04221b690d8882cda180f0cc507248302c37821b69049882c8404221aa9031582ce4180d008f8688830443a22192905fb83314011e0e0102c882c840c7e1c0d0f708318407420fc1010087d541eaa04610629c301418a5008f8de087c44340a0a050e3083014161a019b0047818fe0182019b055081d0434620b4101f086d040042049101e08142e37820d308047c303434620db107e086a44392205af8274838b21667028f01644024e0ade02850c9480a3c17ee02c88641c0a3c0c6202c8863bc18940e4a062d0ff0831dc32c2068101a08348419060d210f3a8024c17df0591060082fbc011a012685f7c2f0402761bc10d028281417dd0093819486b8401260a27869080ca435c20cc501c887c24059219c902058064407b20a27043282cca144f06810513875040b5e05b382c0879043e5205b28513c2254345a0393051382824066e09810604816aa144f0a270dc0872040c12008e8049c1124012602c902854024e1c920093019782254345a1b81002b818240c7e008f8d6880c8e064601408049c392417ee1929059c87064012608bb82c887d840bc20ce10de083f0439c21a050502828b43f620c05045d4024e032203d904328206c09de02410197818fc35a21e8102c0866043f020ef1050a8024c3de20c8f06408023c37e204ef042d8090408e60581011686594135e1c2d06164323e179203988641c320c191e0ca30690832dc0a160bc4865bc0e44100202c904434328e0892050b02168119406820ca30655c14dc0fde0cab0659c0e041b02058104c080a941d020c81029b87294178a0caf81c987e9219570c810653c75040b02054101b54328e158e002d04e08014a191f0c8f00fbc38040f8e0be506008049c17820f0900fb4323e1a420c8f060a8327e08ca0c97843280d0410360393064b82b0e15860abf855f8326e3f4a1ea501c9816940c650abf856382afa15871ca501338243c04760ac2864bc26941927002d05634323e159e0be5044382a52190708f50cea876143eea03290d4a811941906088781a58221c041f0c0101708083c1917059105d080b8407421ce104c8833840d2201908107c73841cf20ce101078321e01820f19060082f0438021bc1010083c4414020aa10708812840221)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581013683094384a042486b5c3e4406221d9086b3c008439ea1bb10e36821b434890d6383e8829243b220f9086adc0b541e3205f906368722419120a81014083194004218e9043682fe41ab60d5f870081ac409c60b1086adc10441f221d6503188292410ca004f0f524355e3f4203b08199c15841f120789061083c6403210d4b85c282a64330a0f450dc287884070a1d8507108361414420d4b0700803041a4205610e988278431c203a107e0808041b5a1bd9017a81f043dc20f6105a0802dc09420911005680ccc1a9f0e01069081f4414920801008b82042066703330700868040fc204108199c20040c621a0105c881644180203b1020880b543d6206ad02368084411aa086d01a0873d41a720ac70133875041a820e8102c086604130205410ca08360406650d4b85e8802b413ca00c10e0c87cb43f2204a1048883cb41a8f0d2106a38352c1c020d2102c88353c1882023b0487801040b4a03b1069087e841f0a00f686a7c2e441a9e0d538e52819243f4a02a50cd2816040d821ad10760808cc15e50d4f8d0082a54107207c1027a80e841f821f5507aa8301435d21df886a5c0b5418010d478400810040ba70cef0ec84026e037209ad0268822440136080b867a80aba0137009b06908202c1a420d3b02e98350e1c0200b70d0687f0407420fc106d681f043dc21a01069f8024e1c020092869fc0304025a0411005082444168105d381088664434220811060082cb41e3204f501ec82e141532198507a286e14070a1d8506c281514100200ad00fa8292410ca07a102778174c00da08cd004b8208a0ba707a102edc1a040bb605d3069f805fe39e207a10fd6833c21a7f1c810e2a83eb413e1080b83e88202c01820d3f006081eb4375a0bad010882d0418221ee1060083f04075a1fc10dd8800821a7f0d3f005b8084418220021060080eb437620e890ebc434fe3f820fc10f7082d0412220d3f0cc883804341a1fc101d083f041b5a07c100bf434fe04221dad06004202e1ff20cd70dd080b541e320a990cc283d14370a03850ec281514015a0d2107568100410020865055881e84101605978340875041a8205810cc083bc43d020cf10e788720210171a5101c980544101609a4804dc722414420c890e38831c408e20a81043880a041602019b0632870343dc20c61075680e841f82020106d687f0408c200b7004d80cde04220d3b81d88335e0b2206ad0f584026e1822199100108300417f202d50d0082e4408221d65004d832ee10220b1101888758201370f9105248242c193609c10563434de0c421a21049083c640a0d018f8de080c8401221a05050287184078200b700c78162c34020b91067182e141532198507a286e14070a1d8506c28188416820c050fc881284122200ad069b81044152a0465004d82924197503478cb8833dc1c0200c1069086a040b220b85054c866141e8a1b8501c2876141c420d850510802b4068e0cc782c882f04126203b102d6866b2068f1bc1019080244340a0a050e308301416821f91025082444068e0d37827a82d52068f0a95023286804068e0d2104f2802b219ef1ead047d4336e18820d210d408336c1a421a81067b803041a421a81069b8231c19a60115015f83484033600ac869bc34dc198e00c1069080afc19ae197103108248419c50cc7815f8162a1a6f02d5069b803041a42058b078c82e14330a0f450dc280e143b0a0d85031082d043f2209110fa0804b41a621bc1019080244198d0d378e30870343dc201ad063086f0407420fc10e70808040a120bc10070834c40ba205310db48035405ea09e10cf287f041ce204610096802dc3e820547069b86a0438321f2d078c805543d5a1c890d108322418e204710540821c405020ca5069d838043502056105e880ec40d621a710d00822dc042218ad02568140416221cf5025483cb41f220d39058080cdc18820597040fc3604005e0981074080e4a0b2f059703b9c09240081033782d28712436a2033703b980e4c084a081f0ea0434ee11220d2b81d8838041a550d37861083c641c410cf78e3886a6415320ceb80cd83c64057d0cdb820a8336c19d61a81061083c641a420e21067b8063e1a420d9900cd8388219ef09210e3081bac05dd0ceb867386a0405aa0f1900aa8688438e20c71043883194194a0ceb0d40806e4135a0891067b83c641242018f047d433de39121a210644831c41502087101408162c38c21ee1063086f041f820201028482f041a6205d10cf287f0408c2012d005b833dc1a6701550600433de194a0e01060087ab407620d2b86798164406121eb10695433ae1c021a8100cd87184381a1ee100d683184378203a107e08738404020bc10698817440a621b69017a8278433ca1fc1073881184025a00b702a381584057e0f190f568722419120a81014080ec419d60e01067b834ae35020d090d54833e410d20b010010834e40a9f0169067f83ab41c021a8102c88341c0a9e0d2b0691c03041a1e0d228695c71440b2d054f8f2480cdc0ee50d0787c887cc41a0e054f00608348e1a461b690e348349e37820fc10d4882cdc39210d2381088348c1a4e0d2b0496872b4166e0db10e48834be1f821a908695c24b437820b210e564349e09221a9107e0839841b621cad017c80ec21a470ca105a08718437820bc10698812440d5a03b082a7c0c34394204910503834c4352202110de083f043e4203210270805841b6205610e568153c1a3f0e01068dc6ab43401054f8508825821a0f0d070687c343c01820591069880ab435221bc101d083f0438c200f906d88153a1a1f0d0f006081644064204610de08080412620b2106308153e18620b410650872b21a1f006b0248872441a1e1e7105564343e37820b368683c341c01820d0f0681c0ab4352203a107e082c241cc20d028687c124439221b41068783804064204e100b0868040a9e0d178ce887ec4140203a10e708080416121b110e008344e1a06021082a7c62b4395a0a1104b08158434e20cad01d88153c16210d0f8de082f041a17) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19a102c082684345201390ef682e9405b208b90641838440d420865066c4320e3d721e39046c837b435aa1b808629c29bc16421bc1019086814140a0c52862fc2f4c3cea1ae9062f81a0418d600c102c88316c15420741053781a843d720b3905188320c120e0d6f83b283312120f0765055a817b40062038f01c083ea43b020d810213816041342198104c08060408721e81074080a5c1e02040702638634435aa090703dbc67b40ef10c838611826fc0bcf09ed04288123c0bce0447071487e040b021ad10d14804e4052e02d90dc086b5411b105e782f380e041f520d8102c08268413021f810152829d41d02022706da821ee10ee0c8107d287c520bcf05e7043d8179c087e044b064087e043342029707d28160413420f01003a82e9416ea1fb5066c421ee08960297078081a0407b21da500c8872043ec204d10de082aec10f50c23843f86f040a621e890fb0824c436c20191012383a2407b20ee10348830c410ca04ef0f3c8364436820c228635c102c01261b6100c883a2407b20865063583804087604ef0ce487fe4190600c102c882a8414de087f077086f040a621e89049881a4418621e7906c886d0406010c838590836c437820fc101908718435220b0f064687f1409221fc90d00431ae071e03810ec0836040b02198104c0806043d020e81014b83c0417920b92862fc196418be0c6b02c88102c19060093850d8246c194f02db03a08329c057e063f850d81d041462063e8653c6ba408160a310035806440f820ee107e087f0400410c8380cd86d8403221c610f7083a2407b21bc107e0814c43d120931059087f0410ca04ef0641810ee0f42019101ec813ba19071ff90ce4831bc00420c83055dc71843dc21bc107e087d84029e01908641c078409a204638231831de1a420c73063b8348419060c978690879d408ca0c97049081a04068209ef079682aec1e32071900db805ec0876068105e282b2c11fe0cb304bb8329a159702a50cd2816040d821d410d6883b04072603e6821dc10ec1c9207bb00098127e054a19a502c081b04093d043b865581abe188202a50dd28160413021d4101c080e9432c208770357807b410a202270221810ea15770abb0565838040182009b029b81fbc156f0c81055b4026e0ade0cc50cb083f84013605bb820082042013700e10f7686f0439c203210d3c83ba438c20f1101b68066c39220491004d82d0436821a0102dd8302e01c200110de083f0438c20db100cd872b20b7704ad0274803040b76043105d3416ee0222083105d342aee05920aba84f7c175411ea19d5019483c640e3201af049a818c413de0957847f825dc0f760e4900db8185213df02a503d286694374a058104d081b0413021d41033282e941d8203a501c983004034e061504f7832041f4a1d95077682dd419820956864bc761435c20bf706908325c0b760d210605834840b2200930cb081edc0dda02010d768336a0f6f00ed0fb681edc1ade0591007087a243ec21d91059682bb40d210d6f8de080f0405da002083dbc25a439da0ced0596826240bc203a107e081c44002207b68049c20040c1e056f01e28024c07120ae10d08835bc0b220a3903b686db4378203a107e080584078219b10730871a407621eb106b9c084412c20cf901bf435be01da1f6d06b7803b43eda0d7302768352c04220d2f0e34435be1ade0d738e3087b8437820fc10db487f04042204ed0010435be0dae050b06a54024e01260d6f00608164401da1f6d06b9825a409da0b2d01088181404021c0486b9c35cc0a120bc1069886da41ac50d738de08718407820d4b001080ab4352218ed01d083f041682099102f0823b40d220b2c86b7c1db436da0b6d01d083f0439c219b10730871a406da0d63819b8124201270c11004980f043f821bc107e0834c414721ee100768352c3ed9009380108024c01da1f6d04b482cb43ec205e10de083f0438c21a9106a5c030409221c9106b683db416810093851c81db436da0b6d0de080e841f821ce10cd88398406da03b1024887244166e030d0f584302e1986196106908302c157f00c1069082afc1a4200930de081424178200e1069886da404220cdb04008183c078a0d3b024842afe33220c11001080f04341a1fc10de080e841f82050905e0803841a620bd90cb687b8419b60801030780f1409221c91055f8026e01821d6d06b682e9a157f02af018682d0218170e7905fc8302c157e018f8e348178404221e91059642afe1f820011066d820040c620abe8661c74b40ade060f04008336c01c2196101b7c3f84106d05bb8cb0834840b760ac78690874b40ade060f04008326a0b7705bb069082b1c19370c9b00b080dba19371bc100708336e1fc208108563c20040c1e03c50318829ac0682050905e086da407620211066b87064199e1c51031982b0e1586002d056380e5a14d71bc10049c0c8402c209610049416ee10d20d110cc8830443a220d4502dd829ac19970347069086a04170a0a990cc283d14370a03850ec28332a14d7056d0796829ac1a4203c10d0687f04378203a107e0803841a6207d905ec839b432da081104008336c157e0341001687f34158e0633064d8729404cd0abf855f8330c18820abf02d7c0194394a090f00204330e394a05a506614336e19b60e010060825b4014218e9009682e9c0b5d0cdb866d80d1e01820d0100b680d1c1c0200c1069081644031e0d210d4081424178208e10070879c41a6205310db487d8401aa0b2102bc837941a6e0e01069086a0401360d210d408352c35021e6d05488066c381a1ee100d68318407420fc10e70808041b5a1bd9009880bd41cda09e10cf287f041ce20461005b8151c0666066d06ab869b407620e010d40869c40d620fb10d0082ab404220b9106b1835ae14da0c0086b1c38441ab61a81070880b541e321c890644871c418e204710540821c405020c650d50823541ac60d670d40834e41cf20bb1028083cb43a021ff904bc82b1c1ad60c9b0133875041ade1d410319816040b4a02a504d2435be0c66) (ReplayFast.packedGroup 6 0x1e4900058687400ee060303e882a9c08071c65056081f9e006e1a1c8553c1a7c11220ca383b28328c0c4a0725031687f843b620aa70690810b417ca0a950f9883724062a00e903f342a9e08ca0aa70f0080b241a420403041781124383204f30409c3104382a00970409816fc08ca1c15041187e941f4a087282dfc16940b7d04f38cb081bac068204f3065541bae3b9218b1050e873e410b7096100b086f043ec20d738432810ea105f082f006dc2f143fa2006b019086f0401b5082f8ee48372401d2082e8201c20043e621dc901f4813ce1b9204f2803bc052c0fa20b2b034f871941582003783b2826aa1657089105954317e118a0c5f030181f44006e01f3070086804172200770207c08741582076f02078100a00ef0e490295400de3c9200370340801dc0acf021d0215c2b040855007780e78209c074605610ec08109c17a219810f40872041702052a801bc1a7c006e01cf80e78118a006f1961001b83804081e0b910d00400de006e077b068881bcc38390c5f80038317c02970b610db0802340e1a014a862fc79240fa20b268209c78641c3206190d0c8104c1432054b026fc137c37a207d68209c02c4099e0413022f86b24079e07ab83d58119a183f1b290cc482ca406521d29069483cc4183e052905608317c00ee01b30df28020c37ca09ab05b980e8a01070083043b401de03661be506b786f9400ee056706cbc76241b12056102708278431c21bc107e08080416421ee107b08085a18bf1cc50ec4836240592056102708278431c21bc107e08080416421ee107b08085c0fb61be4860fc232404be0aeb01d580e7c183e03e305b080f6418be08c506cb806ce13ca1be486cbc6f941c020d6f06cb8372410ae19c886cbc365c068701c3063bc134411220c7680e1c070c0ac10d978f248364c0ac20d2106cb834840b22000b0f9880d0c1a420591000580c84107207c10de080e841f82050905e086da4164201b302f287f0415c21dd10f58835cc0a0e062081a1c0c840f82017104348344434221d110de083f0439c2050905e0879c40ba205310f4487d84164219e507388774436c20191028087ac40aaa0e9101ec81a44183a0ee1026d80c241a121fa901a180f140a8a0f2d042d4365e1ae21ae107968365c0dd60ca3869087804100202c902168119432c20ca301a0865840d6e1bc10190801ac178a0cab86558324c11250ca386888304403da0ca3009582f120dd706eb01b7c658406de01b28375c344434220627070082f943252046503758328e10a201c906518301a0dd70cc5020e868040dd50627800581bae08020321037586d821b2f008d06cb834443252009f0313833140816019686cbc304c03671b690f4487d84042205910db0806cc03210d9386c8879a400521a00862fc0b2418be0593852486f9218bf1be5062f4307e0fa21be5008f8231418bf0e4906c586f941ade0bbb82c882eec08c704d104488118a17770bbb061dc164432aa0c3b062f8166c35d20c630fb08338437821ce10e3080f043f620c1f010b4318e032203d904328318a0b37086502cd825ae0d02086505e5873c43732072301208293c0b021ad10ee0825ac3901059b82078166c08ef0c4101a082acc0b1e1b99023b82f24007e05810d68837c43b8202970f78819040b25059b82c78305437321f0902cd823340b020ab1001f430ee1fda0c3b00d5c207403560d8f819086f0416420507019081f0408c21bc107e08080414721fc10630830ba0357006b040e806aa18770c47060a8209c06ef0377074481a8c36c20b6101b086e241ac20bb7034dc00841ec202010c7040dde0d461b6105b080ddc06c21bc100a782f043d120b2107e087b84117e0aa1015081a6c0d210bbb85f28655435d20bbb0513c3fb4188f1ae90db087d8419c21bc10e708718407821fb1045f8085a17770bbb0ff08311c08921f0905138672409020ab1019783c02188f0cc5062380dec18760a6e81bdc2c843f621bc10e7081384340a0a0501e083be419c20561060280dec1b1e0b210fd886f0439c203c106708008403c2019086c7c28c40df2001d0efc4362e08ca058286bdc7e641f320735001a87fb41d6a06b507a487ad40e921b4902b887e341af60d8b032783e321b1708c500588392414920b73059382d7c1b0f0d870670873843f620aa103a087d841b161f6104c481784378203a107e0871841e2203c1007c86db4043e024700e3808e21b171bc101d34361e0daa0b61023280f641b0604a7877882e640b0209a10ea081e94072d0d838432877921af707d106bd82dce1882034100ba87fb416e50d7b879882d6c118a0e4907f682d7e16be0b87862080d04170e0bbb85dd82f0e1c02195505e18317e18be0e01034080d040b2205d5047a86754016a00f503f687dd406520d7b0d4a8119411c60d8303e9c3104394a07d3032c81d94071e061507d48286c1342074105b287ae434c907d384bd80e5c11de02a50cd2818540b0206c1050d8199407020ec103e986994072a05a50d6a8010437021b4d02534360e0a560d7f8640814a41f4a0d7f06208348412f6039703d286694134206c105d2816341d821d95053282dd405ca0f01065a8182438810d7f832c81d94071e061501c080b6c0b0206a1061c829921af71e750d74835ec194f065903b28185414360ca686bdc024c0c2a0d7b04dfc26fc12e90d7b82948314c1a5f0d2f06bbc164416420db1050086f041f8202010d0282814111a1c01060083014181a19110406434be1906052906978241e18820d2101c083ea41b02090f02c08268413021f810152830e415ca0a750740821ec19020db50df6809643f2a02e50ea883bb419b10d2f86a580fb410a20d2f0585c03040b220e110f0880a8416161bc10f4487d8436c2019107448241a1a5f1eb903298160432ca1a29009c82fb405b201c9046c4320e19060d4b80608164416720e11045d8784405421b6100c882c2c1d121bc10f448241e0d22059105e0824c416421dd1070887e8418610c8386e880fb4091e04470428838a43f02)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd05070281414320a0905008287814151206fb049083c64099e0477032d81cac0d2e1fd90d1286f04074203c104c480d3a0d2f1f6104c48178419c206050de080e841f821ce1010087ba41e2203c10cd887684136201b1007c81ec4111a0205017087ec4380a0697055081d040d421eb9035f80f4c0d76059101418091c186208f9073c82b04061e042e835dc0a84004202d103dc81aea0d7f045302c8838e410a206bf01d941a5e0cb20697047c82b040e4e1eb9045081a1c068207b901688008417f207368343c113c08960297034381cca0e4f06170708818ac17f20d6103508091c0e4e0673040680d8c374206b1074e41c9e3ef2063b01a081c9a0d2f0529038f81ee410a206970f5c81c5a0d2f0e110150800840dbe06d90fd081c1c042206ff02fc867e435f20696832dc17dc0cb6067b038780a840dce02a1037181b6c378203c1001080d840dee06ee833dc7ae40c8602a1037181b6c378203c1001080b440cff06bf03dc4190e1a121db10434833e43e42060b0de080f04004203610518810c436c206b7067086f0439c20d4d0d3c83ba43f620279055082ebc09f1065b847c82b040d26061f02c887ae40cb6064301b080b4414621b6103dc8262419c203a10e70866c405c21fb1034781a1e3ef206868321c19ac0b4606430591c180c0bc20ce107e087384111a02e105914190e378208e1029887d8416420b6105508078412d2065906bc822c400f60bb90321836840cfe0ab1033d867c40ccd05a3801080f043782040d04068029a0cb706a101418091c18620e79077082d843ec20989067086f0407421ce1033c869e41dd20f110374866c40e220a7904d880b8404f2065f04488196c1c7201110d748195c1772087906d082ac40b420079003080b3c14e201a10fdc81604134219810d6886544334203f1014b864041ca20fb90768411de0fa20477034e8168a08ef1a9d0432811dc08ca049d02c1411de0eca096b023b4317e0d721db906dc816e4357219b904dc807941c920c5e84e5c03640eb20b5901ac835640ab2015904e5816fe1c920a9c84e5c317c153904f3868680a74393a050d0fb2871d4108a0077062f8327200ef0e49064e4222e39120c890638811c415020871014086a04164e1a8106328317e093a010783b28037a164f0e49063242d4e0f1a199904cc86fd4371a0b8d0cc680d243a9201990f4c83a640d321c7101fa86a641532038d014c826340e320921078c82d4c0cb20ae70593876341492010704c5c14a418820d2104328262c0fcf1ae906bb830fc36c10b2783e882c9c0a5207db0479c3fb416060763845f81d8a0fb70c410690865543b1a086503ed8262e1b1a046504c541f6e18820d210f3a86ba41aee0ab306a5830fc113a019101ec813bc1c82024100208089c334209a105d28163405ca0cd88593c041c3b190ae787248763215bf1c99064c82d2409320899004e835243daa051904ea80524109a00990d8c83d243e3203bf024982484160606590d8e82b7a0be70b190d9882cc40632039b02f9834840ae21b290ca482a2416521b71048c8746406521f890e94835c435c21b49037080d2410d60ae70581c310416060d7b86208639411ca00e50f8e814641e3a0f9503ca824640ae21e65079881d941af607d105938104e0802071c86bdc35ec0fae071c86bdc2924164f0681046283924164e07ff8f8a83994054a07a50cd2811940b0209a1036086b440cca0ba5076080a5c0ffe0f010e40836943b4a1d948581c2c0c16a7068105a98310406820d7b060fc307c0ae20413016382f0405c21c01053980a1c37821ce101008725407820ce1050082b041542074101ed86c74039e00b103ed4073e08020ac48209c104c039e0341047981a04188208c5005881f9c1c920b27036183104068203a7034080d0418be0b1d045a87434063a1d1d074a8119411161c35059f80ad211170529014382bac07560765025381eec0c8e02a503d286694374a058104d081b04130219650332837c407020f750ef6816341d8203a5021f82d2c382a0e0106208348410ca05570ee8831041a42006104ad80b9409720cc10d168222a0aaf03d900c883ae434020b9106408159417920d65078086dd41aa20d1d0e6042d2e3de2086505a58348407321de505e480904117209af01728256a169703d905a580642074f043502ca838d4089a0695023281d9400bf086504d280a940f4a19a502c0826840d821d410d6882e941d82005f0e78829920d871c55062a8115410aa00550232806041d820581036080e04334a03a30361423ce11e6068104da864741e6209ba8479c3cc411e603a7062f830d415f61c3505608155c138e000b03314155e1d2a091d02008155c0a86082b0f24820ea18bf068101a08317c0baa08f50cea802d401ea07ed0fba801dc118a0aa70690813cc12ea0ac10f0e81d94139504f38294807cc3c921e1d0593820be352a0465047780e8c0d4a038102c0862e418720ae5017282994026a0fa5045c42a9e14921e1c803bc24d40fae07d10f0e81d9415f609750327c2b04135503a78226826ea039f07d100e781a04074e064f0798823ce186a051d049a8317a074f09b50c8e812fe1e6207d680e7c02c4149207e7848e804743c3a0e1d062fc317c1542074104dd81f9c039e01f303318133c359204bf02b34073e3c921ac900e7810ae0856021d01438097c074e02a10de087a243ec2069f0448816440c3a06910413c6584032101cf80e782c9c0d020b47041380e8c07021d8106c0816043302098100c087a041d0208f30651c2f4407f6003705c883202006f016302b0423ce39020233047941f9e0fce1a1d05a387194158209e5001b41f9e112207e7054dc21fc14de0a9a83f3c1f9c3c920ca3015bc164432c21b610fb08262419c21bc101d087384074e19b1017080b9a194707d10d0e8328a0fcf01f30e3282b040fce027b83cd809ec0d371b6101b086d8416c20d61034d80ada0fcf07d103f34317e16421fb1050086f0439c2020101908138407820ce10e008317c000e) (ReplayFast.packedGroup 6 0x5ef069083924156e0c4106908106c18820d7b069082e14330a1b8501c2876141b0a062103d381f44020d07a7852481d941a420c8f056782a521af70d7b062080d040f4e0c4101a080c8c0d02047b03b281a040682094f034080d04137e00df0700803040d360c3b828382c843f620a010de087384040204e106708700416c21b610ee883ec409d5069b834d8323c1a5e0a490567830ea1a5f0bd5004541a6e32c21b610fb08262419c21bc101d08738406421a79077487184078207b10170868041e120c01000681934378a0145013c82c0c0a270e0100608224432c20f09028983004178202e10de08738407820ce1005b81a6a0a2705130006821a40e0e0ba70010809741ac20c3305a04037e0fa200de84dfc175411ea19d50ca281a14016a00f503f687dd416060a4904df814a41a5e080f8232823ba1a5f1a95051386554352a1ae906974253e163a1c5d062e828d40f0a1e85045a874343a3a0b0305248253c3502080f070086a0413ce0c8f8d748304e36c21f61060981e6a13cf0e9502328238c002604a704bd80a94334a1ba502c081b041302066506f882d3407020ec101d287bc4069a043f022e827ac1ba20fa504f381a1e0d0e0b6101ec8323a0d0f1f610de080c8402c21a010351865841e120d1104b04203e1fda08650407837441792068702328238c0026023b0cd286e940d820981076080e941e02005503048354402821b450e6041a1e1d2a1ae902558160432ca013906f882fb43de207270780835440c961c3506bb8352c08ba01c9002e41c9e32a2048f04d08117417320b3901cc822ec07b201908407c24dc1d2a1ae90407811ae18820c810ea0829640b0209a10fc080a940a82046b0255c3104054a04ab001f87c543a6a0fa906da8268414e9046b853a87c5415620db50fca811aa101f080f0423c7e04054a0541052787c540f42019502354203e0b0201390104837c43de2084b022e82ce41176019101ec807041b060c75023a4360e3e2a07a50dd282684130200a905cc80e9407ee0d830e60875440482046e849bc119411c600130640825ec054a19a50dd2872940b0206c104c0824dc07170c41033282d940b0209a1015283ea43d4a038a849bc04e4169a0ec101d2824dc109708510221838a43e2a085d002e424de069a09eb86408729413d60c41049b834843a82066507ba8320436ea1ca506b2424de1aca18c10da6824dc3981094f84a78210e1ba2086506208210c1096080f0fc080e940b0209810ea086e94108d080f8152866940b0206c107608203c0c120d510e208730419820ac90037c31043a82038100374253e129e06bb8640875041a820e8102c086604130201810152815043d020d81043287c5410ea0a4704b1c1a04188209630e40869d40a6a00408523c09040f321c410fce8291a129f0fa504a78283e03021f810152815043e2a0a0f06a881d4437021f9d00a04283e19820ea9025587e7400a9094f82c080824345a08950026411ee38aa0c5504da806d40b0a018507ce81e741606005f832c8017c18820a49023d818c41705047b802a879d403020a09023d8160413021db50ee083024129d005f8dce8015403020a0902c0826043b820c0902d58017c08f701810760828240b0206c104c080e043b8219a5060480c0c3e2a1c4100a081694173a03a5023d4017e060608750e2083104068203810ee080104338206408191c2514086a0595071a8113408aa1a850f9a82c0c0cb219550479829240646030f81878017c03020ec102c081b043a821db50cd28283c04cd005f802f836d414ea09a1052c805940d75005f82328017a061f097f011740c8e0646022f8152866940b0206c10ea086b441d8206bb814b80f5a0647097f01af80c8c0fd70c7500ca86e041aa2029703f58730206470695059f80c8c18820341035d82eec32ea1cb50560808ba0d771f9907cc800d43fda0b5e8191c26fc0c290b3f876086ba41aee06c106a586b04088e039c83d3c26143f320f99001a87fb41d6a06b50f5a80114160606590524823cc16bd0d7b8c72823941e3a0f9503ca87674088a0d9d074281674333a0d7b032c829243e2a02a503d286694374a058104d081b0413021ad10ee0802a41d820dc101d280a5c1e021b8103d3826743cca0b3f00ce41e9e0a520303017f871040f4e032f80e881ca20f4f1b450ea84106e3d3a0415040a81a34376a00150fa283d140e8a0bb501da82c0c0cb21d510fc086b04074a058103608260435a21db5076086e94052e0a490dc0868b415fd0ab78ea287e14168a071905c2866141e8a1b8501c2876141b0a0f8506a2829240eca048f02278112c156e0681014b82bcc08360f00855bc08cc078505ef83f286b2400660d2102f7804743cca1f8d055b81d0e1ba21e1d048e838740e850ab7848e878741c3a0ab701e781a04013e07a7019786e041e0203fb036886d141d521c81066086b440ea2032282f7c1964082e0d2102f7834840b0a198500c282c0a0bdf0b7303c181dfc022a0b028019c0474123a1e1d0f32800cc3a820d410740816043302098102a0865041b020e1d0fc680caa08c70a85005b8248407820f6105c280484330a0f450dc280e143b0a0d850de080804178218e10690802b41c92076505248118c0d3e05ef07c241afe19a6090304fb83c641c920b850cc283d14370a038506c28022a093f1b290ca482ca4123203290e94835c435c21b49037082484099e045f0df28022c1492069704fb82924093e0bbb056dc119415b603af83dd83202093f0bbb07d281194134a07bb024f41a5e3a8a02850e42864a41192044f034b80f0e19020fa50f5081304198219a104d083d4404a21bc903408123c089e044b01e141a5e1ba20d210ea2815bc0d2e071901428721411921929043280eba0d2f1ae10fc282d1410ca0f8506a280ebe075e09c283d5c78640a920e190c8c8186434321d71064281d24090a1989049083c640e320b03032c8133c359203d303a3805a40f55065b844281a24351200850f8283c140e0a1b05058280c143a0a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2107c881e441a661a8101918205c0cb20f31040186a0418ca1a8102578148c13ca037306e4803ac350205b30de082f0401c21e89059083794014605910d548084401761a8107f08147c16720e110ee880a841aaa1fa102b0874c431c203a1010086f641ec20ce903654147e0de60050805dc79a41022195d05f48002c0c020f5d03e08044c0fee0fc104f087f040ac20c110010403ae0622089f0d408028e01461aa0844fc6aa40422089f02c88657401d61fa1005d8164417421c0101d08080414f21da104c8828040a3d00bb86008002c06421bc10f2a817443d120b21028fc01e401ae1f5d077083842113f089f028f816443d120b2106f283d74017600c382708278437820fc105e081f04018500bb805d815840c021b6506088044c151e07f700104147e37820321028f4227e17821bc1019081384001601828257c329408ca08df025782aac0b2205170005818040642083903e0805c408c21bc101d083f0439c20201028482f0401c21e89059083794029a0bd904f087f043c9a0c6105d5815841fc21e69044f81c5e0b22089101734227e113e067785f486aa41eba027904748030404ba0b41061987844004204310708412be17a204af039bc372432ba0071039b87e8403be000b06e486e8402f601330730815841f82195d00088764203bf01df019041cde0e6e1bc102d9c0c840016083e8401c792410060aab028b4200e17a2080303b5c6a040fa20c6503b5821da100708670257c6a04095d0323816a8055418ca0ca501918224417a20f31040181e9c0eca1a8102d986a04013e089f0195c21dc0655089f84f28227a013f009f00388657401c21a690008819dc0ba21da10de080e8406421a690005876420cef1bc101d083f04361205b10d3c83ba40eba03c10134826c401f207b10730871a404220677003486d720cef0677038b81c4c0ff20b5d0dd841c4e00420af905d880c240a0207130e80812a406ba0670838bc355c048e026904d880b4c06010677813c821941aae1aa1033b80d8e15820072833bc27940c8e1ea5002b875940bf204f883d3c1d940f4d08038f248002c3aba032103e0805c437820fc10e70803843caa05310db487f041ce2080306e4801c432ba0211003c81d94350208df0f34819dc0ce70bb106ae8136c004106778280819dc0e6f00e1004f879a40016055d00b881cdc01821e710298812a43a020f6d033841cde39c20e7102804027e32ba1d90833bc136c0a520021033b82144039209390e6087e040b021ad10d14804e4003e02d9055c801720cef0af900284200e0eca09e501b940c8e0eca1a81008380c8c10061a810798819dc013e069b8db4871a437820fc10270800440ac20cda804fc08441caa00370d4080c8409c21b0901e08158409a20c110cc88344400420811002880c2434d2001104288072407420fc10cd8876841cc203b1003083804055e1a01015082e441a120d01051287e043342009f02c08268412ba1d4100ae86b4412a2020907a88797410ee069b04f3c3804064204e102b08680409a20b91000f8320406a20fa507b2809420d3709f9023a400de378200e10408866440fc20036833bc792400160677009dc0c840f821bc107e086da413c2013b02b0419de00a209e503794200e10d2094f0f248002c107207c101d083f040bca09e10fe08158409a20f31006f80d043502002105fc833e40c221aa10580803bc086e0803022bc115c184a0c4106d082b040b4200ef022b819dc074a1ea1072e826040d36038106c081604130202a5074081f2c394a0c80834dc6e940082006503e54200e3f020c250401826fe3b82194102c0866043f020d410ec080e8c087d080382c0819041bf2080284a7c253c137e069b00708059c1021069b8de08058401bf0fe105f082582137f0fe104088038434d200110de080e841f8203c10cd88398400420cf901574253e0ac204e104f086f041f8200e103e0811ee09f608108191c18940b670dc90580827940b6603738d4082c0437a2089e82d9c21dc3a8205b301b9434ce0c5a00b701e087f041ec21bc107e080804178200e103e08638400160d330652831940eca03230ec88204419de00ca8191c1194020f0f3103d3c1e9c06571d4106a083a040b02198104c08150432820d8104f280caa0f4f0877046fc3104068207d1046f835ee08ca07ba846fc191c008f02a50cd2816040d8203810ee083704060602ff0e208011c048208de82f7c205c0afd0adf82628631406e20945032e869743532009902c2875c43e8a07850222865140c421a2106b8824840ae20507059086f0406420adf013587804022a088b846282d4e0c620a7b853d83c9438320a4905a986a04111604f3001f8317c1c021a8102f786a040836065b03d58127c01820817016d865c417660b86820dc006400920c2106cc8166405de018b8fb08062c0bc105ef852e8726411320149004c87c64058e0b870231c2f041cc21c010f2486f041f8202010e3086a44140202ea862fc317c1e9209b6862fc317c093f050504db4317e18be07ab83a4826da18bf0c5f032dc2614136d0c5f848d8141c18be0ce780608631406e21971067380b6a18bf0b2104e5c6f040642006a8279c6d24136d088b813a87da41ed2054d07b881dc43ab21c2102f4867a436e2055b069083dc4170e1e2082adc79240ab50b538f8482dbc007f015904db42dbe188203410d4082dbc16e709b904db42dbe136e09850fcc83e64006a0f4903a481414108a0045064486d243faa0b6705b782dcc16bf091b05cfc29cc138e02d685b9c1b5408ca0b7305cf82d7a16e7064904538196416e50a7b82f9816de3c2a0a4904dbc2194136e03d781c0876041b0205810cc08260403021e81074080a5c072603d684dbc0e3c136e0ad702db80e4a136f09b701c9825ac1902058f05e486e6414f6003e856fc25c4001e05f3806083484350208c50058817cc1c020d210d4082b7c0d020d210d4082d4c3502088b02798272c18be0e010060834840cb60d2103d583484093e0d21035f8348408c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb050d81d041802006b0fe880c84107207c1023082bac378203a107e08080436d202f50fe08318414260db384488186a1427021f0509436be3e120ed50caa836bc3e1207a1076a436be15620daf017bc0fdc05ee05f104c0877c21b5f1f710f7880ac40b020df086d5c292418690d9f8d4e8368e183e1a148555c1dc43ab20819060fc17cc11e600c106908307c130a0d1500a2807143d8a02990f8c80614090a07450f4283a140d0a1a850192839140a2a01210370812fc124204010555816440eb6052705b080f641f620f3102a983724188a01df83b28215a0aa7055300ef8002a0eb70527030582d8437820691019082644001603a105d08300215570897029386d841e620aab0127c093c0266075b00b94093e0016032103e086f041f82050905e086da401aa0b21051c8278435ba056101aa81c5c34220aa1036f80842112f05270dc482d820bdf0b1901cd817bc10770d2102b8873140ece1b290ca482ca4123203290d7086d2406921be50524818c40c670373026fc15c41e32081b862080d041a421a81040d8200e1a421a8104018348435020a7b0090825640c420a210d7082eec014a067b869082e1415321b190cc2832141e8a0e050dc287884070a1d8507108361435c2067b0581c3484078a0bbb03ebc23cc183f0e0106908307c1a4200af069081e1c0fae0d21058183484080204df0690812fc0ebe000b03198150c1e62083a8319c3614107e062506e4815140eca0d2105c282a64330a0f450dc280e143b0a1ae10056818cc0a4e0d2104f28065c112e0a948319c6a94154a0c810ea0835040b0219810e128650413ca034103198015c36a20c5102d28109413821fcd03204137e1c3204df064242c0e3652194905948246406521d290d7086d24069204bf05818196413ca021b046482b041e6209aa810dc3cc40496021b00cb83384049e0c3e810dc2f9408ca005b802d8191a0faf06b907b88788436e2040102a181f5c37a207e8860fc297416920119056e80b74093208990694802741a921ed5028c82754109a1b1907a487374058e0921060f82f0417420e610170870040cb21bc101d083f0439c2020102d88281438c203c103888768413620991000886c4419c20a010d8e83cc40802059105b080f64069e0691010d803040b220691077087a4412d202c305a0802841b46024381088764410221d610414835740a010da386e48215c19b9021b84328279404960ee10f48879243df21f15010d831de3aca1ae90606423ce1a42190d040083b140d8a1ac5016281c741f1a0c350c8e81474126a0ac5050c80b24031a09210479812fe343a1be506908334c015a0921025f8301e080208c6825fc2474092a04be8479c3c641606065904798301c0fa20c7706d1804dc1e6202430fd086e8417820d9f06d3c2f041cc21c010de083f0404021c6101e086db414020c2e86cfc6f040b621c6101e083a241b3e0667806087e843e421ba105d080b84380203a10e70808043b4209b105bc86c4419c20a01006b80844032206670201c65541ae506678708807841b220a1d0f08800841762097903334368e0c4a1fe10121804dc3f420da305e086e843f42040286d1c6e8437820ba101708700438c203c1077c80e8439c2020103c78367e09ba00c101b08008408060d9b867c87e8405420d9b00608784401420c3307908637439c208dc86cdc6e8416821c010161808041401078f8ed08338414020191006b807840f1e00208603c3cc4180e09e5063b804da180f09e501218160e3f421ba1064fc2f0405c21bc10e70833840c0508f38f248279411e60f31064f8090e0c9e1c64864fc2194049609a50232810b435d20d7706a581bcc03d9067b813582004076e07d1033d818c41a4219550744802b410ca03d701c781bdc193e00c106908196419960c770053c092c38a200a102728029c0b5f0c410232816bc3d4900a7854a86ba40f36019101ec813bc0f420545005386f04064204e102d88158405ae0d910f3c82e84048603a104d84327e02660d21063b81584193e035b869080f641f620d9100f0879e409de1ba101ad87fe40f420ba102c1804ae17820e610649c6f041f8203210d48832ae1c0208738e48814b4340105838de081514074205b104d88199e0a021d00864fc327c0ddf1ae903cd80642193f0c9f054a41bde3c92006b05258163c064203ff01ec86f04152a1f6101f5419ee0c4a1f0902a2819ec0dcf0d210056419ee0cf60713869087c24159e0544833dc2a5435d2067b0fb081c4a0cf71bc10190801ac0f36071380c880f6432aa086501eb81e84071e04ee8401c2a14016e03c10fe086f041f820bc103e08069c35020803069086c64190a0e050d7080b5c17770d2102f980f121007092100a48122411121d21016b8200a034f0949049082562103700dd04a2810d40b2a084d0d0c87414337205590e3a83614350a1c890e9481c641242081b02f9872d210370a4905af81a5408ca081b022dc116c13970bc104e58069a10371db10f8486554103604cb85af80bbc3ec2079b04e54206e10361c750ca687fa4159f0a49056780e3c07021d8106c0816043302098100c087a041d02039302654206e10360c4101a08028c0a3e086501eb80e3c1776024b86208011c06810bbb85dd807cc04950bbb8f2482eec0d97046504d24147e11560c008051c10d40b2a069502328116e10ca045b019a801843ba1081b85e082e8405c21c010de080e8439c202010190871840782071106708280400d6019b01a78006c154206a1040d803ae1882034102ca81a5401d6045b861c82e940b0209a10ea086b4432a20393022d403ae08ca0865019a8299400c203d900c88658410f21ba105e082e84378203a10270829e400f20560840dc0f5c071e024b81258206c0725024b84b58092a06e71d2904db417be0442048904448708412920c210e90817bc102f08170257c6a04100705f307e84205e350208890191c3f441a421a810e4482884191202210e388052418e20489023882a043842087104a480a041842) (ReplayFast.packedGroup 6 0x1050f0286714138a0f31003f8792406aa0741055087ae41fc2067f04b0816440e0e0d1100108774402221eb10150838420cff065f033f81644340a0a05060282c1a170f08c505dd817cc0c6219c50f7a87854396a0e15015a83f94133a0b870609c023418250b87860a8685414920b870f2480e4c192e07cb8740826041b02038e86e3c6ca432920a890594824643a321d290d7086d2406920dc703ebc33140be607d686e3c12cc17871f6102f08338437820fc10e7080c8438c21a910fd88066c154200630f2482f0c0e3f0e01020e86802178702c90df2818c414920bc280b9c1b3c1127062506e4830f43ec21bc10270828140ac208930309c02341819089386ea82a740eca0465042bc215c13ca1b99002980d04138208930320821dc3282061280efc100403be064f844882a741e62064f0013c2d841f6200270de08180a0c9f076504f281a8c0c9e029480efc1b3c0e071f610381815820d9f0b610db080f641d7206cf03128372403be0c3c8367c1d940b22019706ea811941e62196102b0813843a6218e10de080e8404020bc10470803840ba21b690f448035416420a3903ec86f643c620f6101ef80d5432aa072b01b081b3c0d2201730305c182c12d2043d031c86b7202e70865070882fe412d21e910cec87ae402221add0108817e4107a0e55001e805cc3cd2061b0ee88792436021d61029481c7c00c2016906808371c18820f390fc080a9418720ef103e58348418720ae50172813620f9702510ea881f2c09b20195065a832043fba07dd0f7881b041fb90dc782c08750412a2020906e380d043b821bdd05ee819021b8f09f903a88013403f20cc10c68866841902025104d083d421b77092506cfc367c1b7f068101a0836fc18820dbb03408371c1c0200c104d58374c13760c41022480d2c13ca07b306868006438ea02ef00c5870640c4a03910f8482dbc1d8907b383d981a040682052b05cf838041cd21d690d0c8327c118a063104014327e143203910f988001c162200e10f7686f0439c21c6101b68066c05d50b9f81358246c06160a13031287c24011204df07c68147438ca0a1d04e783684173e042d023283804193e03f7055081d040d421eb90432830043c92006b0fe880c84107207c100b881184378203a107e08738404020fd900a682f643c6209e10fe08793418c20db305d581584043e0dd905e8807b4038e098706f9c64741bdf0681061a810b403da02c9049a837ae10ca0465055c87744390200610d6881604054a0c39075280f7406690987801887744174e0061075c82844130e0de787c6810b4070f08650232872940717038b06b24261e02220c810fc882fc41d42098701c78310414e21fb902c0866043a8203810eee8320400820fa501c340fde16421bc1019080b5a193f0bc105d08398438020c9f0de080e841f820201074480c8434f20ee90e3083c44078202690d488280400d6027903a08087c038e1a0101fb80304154202890da082ab207ef18ad0033813a402220a110d26414ae11ea19d5030c869d40a6a052b04abc185404d609348295c09ac0c620b5f0d4a811941236030b02958792407261d4106a083a040b02198104c080a941de205410ca08360412ae0dd78d4080a041bad095786ed80e3c12ae036b8690876140085095780218275406520921078c8377c1bc60ce70f848255c0d02034101b58377407ed095782fa80daa19cf0ce7002180c141ab209570d4a4378e0c32004286efc1a1400850ddb830a8375e071e00428295c14ac054608e302958373e394a1a65033282d940b0209a1015283ea4071e03968151c2e443d720741015182c820f670f710d5c8158c0d8a0631040d40d2e082a081503da817740a920db9000a872743fca026b0c86829240c62091b018586a3406960bc10e008272c378202010f848718407820a010cee82a840e820da103d940d2e14261f090cee8368406961ba100308284c3e1219dd06d08373c112a1a2d04ee808240b020ab100c0829c434120d5107644373e0f4200d10158877c40b02098106f8817c43de203f681a5c01ac064207c1023086f041f820201059087f0418c20aa103a081ece0d421eb9010f80774006209390f148372c3c7109bb860f872d41fca06150c92820640cd209bb05a9823ce11e60bc484ddc26ec0f66000b020081d7a0f67040103d98145a1377062504dd4374e3a921e99034c8374c183e1ef486e9c374c069608ab050940d2e14260ceb8d40871c435320cea86e9c7c241ba608fb00f98001c15420741035087ae406960dce86e9c22ac00d6030b019081f0408c21bc107e08080416421fc1063082a840e8206a10f5c8087c1b9f06810dfa87b7417ea1e8d04fa822741b42093900188373c00621f3886e7c0ce41b970a7102c0804e213570885034486a240332070503b880c1400921d050282804143c0a09e504d58046c16a609c4808dc0e443e62011a84d5c67140be609c504d580aee080202ba84d5c792438320f3103b2835ec13560dc38fd88738419c2019684d5c065c3ec205e10de083f0407820a2d01aa82a840e820a31059c800840f7202a10428826ac11f10d7b8fbc811941af6024b03234371e14aa1e190e2a831541dba0fad0782876e4053a0dc7060f838521b8f026b0c8e829240c620b5f05c1879241b8e02f78f84867d407ee02f705cc806a41b850dc7847d8284a1b7718e5047281b743e3a0f1d0c8c82c140b7207950fb2876741b3a0dbb060f826721b77044906dd8267404d6071c86ddc18c414920b5f0732811941b761f0900368371c009703410f5280a94334a05810360877041b8204bb00254371e0cb20dc70185c07cc15d6006a86e3c06741b420dc701fb82ac41de206f102c08660435a21af1018581a041f2a07950e4040c2e052e19f101854371e0da2048101fb82ac417320dc384d08654434110dbf858e81ae4346a0c5d011a83864360a0f950286820d41b7e0c1f015a436fe04d60dab0135830d40c620daf06ddc246c14270a1306dbc278402660fc103e0801aa1427)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13c8367c1b3c0182059100a7807843cf2021107bc872b436820c308367c2cb40d9e1e3d003c805e4067506cf8656868040422006900cd87244195604ad0e7a4368e3c92071f019086f0401c21e690d808657433920ead03d08655410ae0c1f81c080ea40b0206c1077883f7401971ef104f84215e071e024b04d2412fe0c4a072501c88372415be0c7b0ce480b5413ee04bf03b28215a159f02c9068f87c24159e19c8868fc17cc18f504df8e448688414420c890110871c402920c710244811c411120a810e10821c4129202810610874840b0e0817046382b7c0892015506528137c3502062501c887c241f220acf05804137e1ac606338d4083e440c620a490257c12bc35020633069086a041a5201490d8c8137c3639063386dd812240c6609148257c04541a421a8103108688409be0d7086b1c7cc41ac604af068f8174e178200e102e94347e378203210d3c83ba41e22047b0d34800443dda03a107e087384344a0e6101b68124439220cef068f811ec3dda1ce101b6812443922064f07008030434020b370274812b4368208e900e38302a1a3f0279006082cdc09620f6d01d883ec41d3904af82c587ab414da1c61060586f043b220bc106774358e1ac604af04088347c0b161ee107e08278401950d1f868f8193e1c021c910581c62b434010d1f869886f0409c20d1f02b0412be34d200110257836fe01c21eed0de08738438c2036d00cd81244392204728257c0e841f8219b1073080aba1ac7032103e08118437820fc1010081424178200e1069886da413c20c610408815840336199106b140d0e089205f3000182aae0e320f19056fc03041a421a81056f817be350205ef0555838041a4207d101a186a04095e0e01069086a04124a0b25044483814320a0a890490836fc353904af825782c0c1242064f060f833141c4a0da28327c749436b21d590ecc874641c0200c103278368e183e012506df8368a0c9f00d907ac870f41d32075905ac80d641ab2055900ac87964347a0a3d011e81f140be61ac5032782a740d9e1f610de0813840ac20dc70449412be095e032281a1c0d0c0c271a81011080524091208890e108252418421d21013583e44149208c681a1c0d0c1a42081b04908222c02a601b30309809fa111709e5054e4206e02421b1906428788412b20e210d70809ac10020a49037340d0e124a0b25070286414151209210309c36fc02e701e5064e82454353a026b0d648687215570aab069086a040892017307008348435020613069080d0c350200b7008780f043f821bc107e082f040f82074f069082484170a0a990cc2832141e8a0e050dc287884070a1d85071086b8404d60801040d40d0e06861a8106448088438e20c710244811c411120a810e10821c405020c210e90809ac10360f9081a1c0d0c01820d210445819ec1b7e1e1d0ec681f94123a011d0fc687994122a0c9d00f286a7404d6081b0d0e4222e1b8a01c50f6280a64030a048503a287a141d0a06850d4280484111604f7016282d4c0929088b824a8222c14f70401016240d0e365219890ca482a2416521b71048c80ca43f121d290d7086d240dc203490df280d0c0c4a0391053d80b2206870343044580b2206870343018bc0c840f8204610de083f0404021f61059087f0418c2019b017d40d0e0e3e0343018b80bae14721b6d05b686f041f821ce10e30836c406da02ea818bc0c5c0182096d05e180c4e01820d3105908124436820aa085e1c6f0438c20f1101e082f0c017f0e0106d8828041f820201000886a4438021c910d00862b4017e081085e1c30bc1786041f82c882a840e82087f01ef8018c07c2021f008883a44055a1a91050883de407420fc100c88264438d206910f3c80842062f03170693c2c841a4e0db0818bc2a840e8203070e3080f0418560bc3017d40c1e37820d310fb08018c3dc20fc10fe080bee080203de81a1c19643cda019b0e3087b8417861bc107e08038413c2040101a14184e39320b490694802741a921ed5028c827540292084d0d8c87c64058e092105e08398438021bc107e08080438c21a9105008066c15421b1d03098018c11160a138f9882b120c27062501c8829ec15890173806c83a643a4a07590dac82d6406b21d5906ac876641292095900ac879643a32092106cf86b141037063106ddc348435020dbb069086a0410361a8100b986a04170e0d210463807940c260c9d0df2815c419a60e1d048d8284c3e120e3d018580874156207a106d080bec060e0ab103d080bec062e041f0189818f4063d0307818b80204083e0dd1018980c7c3c12010903d080c1a0c271ae102b88334c0cf50b8783738248418c9017383eb818ce1a42063300efc3614136d07d78e44826da10370889070282a241e320571040d86a721b77094904ac818cc15390d9f8f9880aea155708170555803043b8a0dc500928307a15570aab06908381416070d2100908256416050aab85558380439320c99060f83892155709210555801243b320c1f0c9242aae15560d9f0382836ec15110d9f86cf8307c0fae066906dd4367e36b21d1906ddc38041b760d9f0ce2817cc13890d9f8479817cc0f8a0d9e86ddc36ec1c0200c106cf803641eb21c3d074c81d6416b2035906ac8156402b21a3d051e808f40f8a0a9d00ef822440802017306e3c1344112200c103d18348438320dc70cb086d843ec2098902f083384378203a107e087384064201610d02828141dd20f1101e0866c43b421a91051680b843f620b870700803040aee061303bbc380401820d2102c88301405ae0885034486a24010a0199078286c14160a03050e82838140a0a09c503bb804b40c6206590f2486a7414920a4b01ff87de40cbe0b0d0518822840e350613806c83d64387a0fc5074c81d6416b2035906ac8156402b21ac50309818c41baa07930f2482a7414920465047186f140e02042701c782b0c06810b8785c38380401820f5907e281f140be6078a85c3c2e1c01820d21003f8149c11e5007f844280664360a0b050e82838140a0a) (ReplayFast.packedGroup 6 0x38f03d080e043b0205810cc0815043aea19410181823c400b206410dcc83e840ae90dc78e0a8025c13ff08650f52411ce08e609fe8583c6f0411c200e1059082c1c183f19550025c0d0410ca07a1002583104018206f30e5280194190203e5060f8371c384a0f3d02c081b041be2073d00654371e00821c5101b382d040d420dc68025c012c071e03810ec080ea40b021981036083bc40a82194107ee80c0c3de208f10ef282704373206408583c7b841f8209e10695419fe1a6202ad0d4880db4378203a107e08738409c20711073087bb41a560e010379833be19de0117808b82c4217870bc3003fc03843dda1bc10e7080c8438c2036d038d42f0e17860ac382708278437820fc1069881f043dc2071b80cd832aa17870bc3037980c7c0256071b03c9c124439220c8d045b41c6e016e02ad0d4880e841f8219b1053c826c438d20d5f037980ffe0ac21d11050580aba1abf007106af8657404220079033982c4217870bc3018fc0f043f821bc107e0834c40f820caa85e1c04ac0cf60e01037981584367a1d110439803040de60b53869886a4437820fc102d8829a438c20f1105a9816c414d200cd059e42d4e1b6200cd0c9680cf418d20b4100e386be4395a03e10010419ee19de0d1b82ae82c4206ff00b701e083d843782020105e08238401c20d310c708724406fe0e01037982c0a06ff0d2b0389c16440de605ef824887244191a0cf5059b86f040a120bc10155434ae0ac20fe1065d40d1e0cb21d3d02c587ab405220a6d0605871843dc203470de083f040a120bc106988174413c219e50fe0804b4199606f3044887ab41a550ccb82b082c0e19de0b030588420ee102e083b04fb8240c19a60aab06a7812be170a0a990cc283d14370a038506c281f441a4204be8567c6ca432920b29048c80ca43a421ae10da480d2410760acf06a7c34841a9e06f38d4081bcc12910d4f826f818b4150a00b7049082b7c07821fc105c282a64330a0f45070286e143c4203850ec2836140c421ae10de083f0419a600e1069881f041a9e0d1f8690820041a3e0631052481124095d0d4f80058353c10220ccb0d96817ba199703c507008332c01810acf8200836ea11e706250198818b409be07d1047986a040646044901c882b3c1a4209f7048181c4c06fe03238d40804ec0441037f8d9486524165209190da480d24095e02c88389c334c15560b85054c866141e8a1b8501c2836140e2608008567c322438e20c71023882a0410e20281025783e4211e70817068f8100411e50343818c82a140ade058701a18137e1a421a81026f82b3c092603bf056f42b3e159e0bbb869083214155619888567c2b3c02770d21009082aac0dc10acf856781bce1a420959055587462159f0acf069081bcc1a420aab0702878840c42013a8379c6ca432920a89059486dc4123203290fc4874a41ae21ae10da480d240de60dbb8164836ec0be60cc486ddc18c408920f2502c9812ba159f0625039282b7c0566090304fb82b3c1a420aab066982e141532198507a283814370a1e2101c2836141b760713838982eea1b77080101c880f140bdf005b02f782a140e4a013b869082aac170a0a990cc283d14370a03850ec2838841b0a061d009d8348410020bbb031886b24089200a506dd404ee0af60d21056f80b5413ee0cd304f282194097e1f31009d838040182037f064bc0c840f821bc107e082f0401c21f6104f0820440ac20ae10cc880ec40e160b2c81bfc0dfc1a4204d1064b805fe0cb2038f01c0876040b021981077887a0415e6017f02a280c8c1c020d1b040840c8e34d200110f7680e841f821ce10cd88398406da080b024840dfe0ac204e10de0803841a6208110665c193c0cb20ccb0367c02841606012c809dc22440ba60e01023d8038400221eed0de083f0439c2048d0730871a40bc2036d019d83804018206590665813ee0142012d027d40cee392204fb8d00814b4095a03b10d3883ec404220b2d0034873d20ba703210de08174a097f03c5042b415ee0ade1f850798815ec00b702d504fb8334c13ca005a8567c6ca432920b29048c874a4369203490df282b3c118a0d210d948652415120b290db8824643a3203290fc4874a41ae21ae10da481b8406920921025f81bce0c3a06f3016a827dc31ea1be504f28219410ae056f0662813ec06760893844981c7c0642083903e0805c408c21bc101d083f0439c2020104708038436d21e890fb082c8417b21e3104f087f043c9a0c610f348158404f2019b0eb0804ec0d9e061101bf82cb202770211009d8684418220b2d001083b84395a01c7023c4224e102200e10d34800443dda0dbf0de080e841f821ce101908138402c21c610788803e438d205e106d880db403361c910248803040ac2089307008030407121a11036b8084438221cad07a0833cc022108938449838040182096d0da086804395a04ad0c5680444182209608449c2cb416820dc702c883b8418610dc787a0872b20677033b07f08158409c209e10de083f041a6207c10f708066c0c9d04fb84488368c09f6033b8f24834f4067606f382f7815bc050a0f310c9486f9413ca076504e7821dc0de5033b816a827dc37ca09e5043280cec10af0f31002dc1d940496005a819dc15bc198a071f0190820e40f8201710de080e841f821ce10db487a243ec20de505ec827843f821e4d013c80cec11220f2d042b80e043b0205810cc080a940a821941075280c0c3aca0dc701a0878f406c2002105fc805e40c8208930284879540b22013d003c4224e138202a1047887fe437610dc78596813e43cf2014f063680842067705610cc882b8404220b2d0367c16443d220690827dc13ec01820321041c81f0408c21bc101d083f04040200e1069886da43ec20b21017a87f0418c21d9100cd83644195a1c9105968084400d2053d0e7a80084327a093d05a080f8439590da386d183804102200e10d34800443dda0dbf0de080e841f821ce101908123438c203c10cd8829e401f21c6902f0836c406da019b024881b3c0b22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ce103ec804c413c20e7102b08033418ca0cd501af81b94194a05f9059c823040c8a1dc90e8886de202cf1ee1063083f04040209e10fe0811840ac200b700058059c02f5084f85e88044c109e00ef02238072c354200510fd087c8408a20b3905a08329439420223006086a04037a00a1006987684118203a10ee4872a4195202108111c088c0082038102c080a94119d00e7807386a0418ca08c3000580c840f821bc107e0879543ce205d10db4824c4164219e50fe0802dc0da608a28073c22cc01cd00b380598164405ce08b3000580c840f821bc107e08142417821b690590827843f820561005b838443ba21a8102c887ac4054202f9001083044003d02e78173822ce015604e101e08060c016e01678ff087724027f1a81009f8172402ce012f8097801ea05cf000b0190820e40f8204610de080e841f820201028482f040ba21d550db487a2416420de502f2827843f820c6102b0802dc05ce1dd1045980304350204a105a08139411821dc90d9e87444018e05910f58812dc10d20c11001080a84376104b784b08084419f202f90010828441c2100c78108816443d221ee48059c02cc018e06d38369812dc17821e7102e886da412620b2106f28300435021e490f988002c1fa20c6503e0811841f8202010cf287f0418c2086301e58084410be002103fb86a841b420ac102d0833043f0219a102c08268412a201510f2881e8401a104b78de080c84001603cb041f4279e05aa015506528319413ce1f8101d28160413021d410dd28220a13cf00ef0d5081eec110602a503d2866940b0209a1036086b4412a203810ee086f741ea2015104aa8370413ce0681006086a0417a21fa10f9087204096e0c4101a086a041386022701e187182044f0227025d86a04113606230e56823043b9209930060879c40ba20f21005087ea213271bc10d8480ec4174202e101d0873843b421b110f7c8084439520308825dc280404021c0101d84089e3d721ebd00e580104044e0051016880ec417820ba10de080e8407821da1001083c8417f20d010320833043aa20ebd035e81d443da20bdc825bc002c064207c1023086f041f8202010f388174436d20b210cf287f0418c200b7031183c843df21fa9018480284395a003d000f4279e13ce0851066080d44088509e780288279c096e04bb0e3080f040c4504bb8de082f040762000b03e0811841f8202010fe0831840c470c41006080d040d421ca1015082d0400421f91069c801040c820c5102d286af4084904b7825b80d040f820fc10fe0802dc0c460cf90010812ea096f000b025b8270e016e089b81e080f0e378203c2825bc0d04096e0623831186a040016032103e086f041f8205d10db48278433ca1ef902b080c241a22001f84608772404210623831186a041e420d0106608754410a2055104808014407861bc1027087ba438c20561026883444003e036500e58226c19020f6500e94188e3b4203a105d080ec2096f0869067c812dc07870bc101d8412de37821ee901e0800841a7202d101b28190412021cc103a8812da13cf006104f380f2e3b92007b8d408230213cf09e70de0801ec1c021a810196802dc157a1a0d0fe080e841f821bd903e08230406ca02bd0d00401ee00f61a810db480844395208c0803dc01ec068204bb869c819040975007b8700821a419f205cd0010868343f8203a107e086f640f821ce90d008240417221d5101a8832020ad70ca502b58310435021a6d0d50801ec16720ce8803dc2b0400f60363002880f2c07861b8104608188c17220dd1022381c0413861f810d60816940b0206c101c0837041326004102fc87e440c8a02f28555c2aac06320a8502b78161c09be044902f98047c1a4203430555c2aac15be02d50159823cc06471a8101df8052211e708f3069086a0406460bbb05678348406460bbb041d80c8c0de60aab8d40822241a420e05055582a220de706f305ddc6a04177604888379c11240de60d21009d86a04191202210e38831c408e20a81043880a043a420817046381e4408920632809dc04ec0ae21cc5048186ca432920b29048c86b843692034906dd41bce350206f3069086a04170a0a990cc283d14370a03850ec28288419a60d4f02008347a0de706f301a3c6a0439120f190e9441bce155601550644871c418e2047105408708410e20281061083194194a06330f98827941c0206f3079680d1c01821a8102c881bcc0642083903e0805c408c21bc101d083f0439c20201028482f041a620531049882c843c621fc1073883184016e019b0248872441a0209cf006086a040de607930c9680cf416020b410e2886d04061a1cad0088834e41cf20bb102a78344c1c020c41006086a04064204e100b08345c140e049101088340a1a2f1b410d008345c395a0a11060f8340c1c020c410d4087244315a09610e5e8158417a20cad0d3880ec41cc20fc1000882c441f220773040f4307e04221c690d8883f0439c200110d4880b84392218ad04b080ec4397a024902b08010417a206b1040f82c441f210d138de082f043aaa1b6906894273e0a0209cf060f82c04191a0cf505a083d04395a028301238740432ba02aa81a3c0d1c06fe06f305e186a04139e067f070081bcc166e06f30389834c4055a1a910de080e841f8204e10d84816c4078219b10ed0826c41cc2056102808202c055e1aa90505820a418220d11001080c2404620d08859bc6574166e0e01037980db439c21eed008b42cde09221c91064682cdc34021bc10c56803841621067f8580819fc09221c91068082c1c1c0206f305e880fbc00960e01037982f0401c20cee8025c6f0438c2004b06d8828041f82020100088700419dd0b07858381bcc09c21c6102b0811cc00960fe10ce8836c407420fc103888004419750473823980fbe12ba068106e38225407de1a810e4480e3a07df03ef0620812f413560cbd025e81604134205410c5e8169c3c82014084d5c2684389202490065c3ea4008103ef8ec080fbc382a08bd005e87cf208e71f5102398371c0682) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8af8ee4871e200e7007304578267c0d0203410690805bc11ea0ddd0182835643b0a03290273824d41c92098f02c087504197a0c8104d981164012a027c84d9c26cc10ca1f1504d783354184a02c1012081e6407cf04250e20870941282058104d1c71f418b1099f86e883e94354a04c10f8a833043f021ac102c081b043b6a1dc106e08192c133e0c4104d183484060a0d5904afc7614065204d3049a414ce31ca08e50072831f41f2a07950ece8367408fa087d0f8a80a940f4a007d0cd286e940b0209a10cc081b0413021ad10c54868a402720f750ee080684174a0c29076083704074a1cc10660814cc0d020d2104af81a0406820fa10fde8190407ce091e84afc257c06720cd900d4834d41e020fb50e204257e33e20fbd0e408120412be091f834080d04090206bd0dc0810a4372a07bd048f4257e37021c4d0dca81bd4123f1f390454414ce377a0bbd01de87b2419b20129029980d0409020429025a825040c8105338e40802040a65025b84c283ad40d6a0f4903a48141413720159042280114366a0f35010a82e1419121b49036a86ad412420f19038c81194114e065903b28259c04b60257862080d0404ae0681062080d04123e0681062080d0412be08b5005a8020412a60143062080d04128e06810620823dc19021d41052c835040b0209a10cc0806040a821d7504998716432820f010e2482b243b4a005700798170c18b1025b8cf887a8419021d41052c835041d02058104d086604130201810538815043d0209c906c08096c39021ff1069a81d440c1204d10dc081c04372a1dbd00448245c143606a103a087ae40a16053f8d2c810e41b7a07788285c7b24189a1e29019e8114439520d010fe28142c018204e10d8487ba40b620a690e3080f040ac21a6d0ddc82cf4168202d100668008400e21ff501f0821be04221b69065486f04074204e103d88158403c21bb08085c3e4404d60fd10085807cc18ca1a810331821bc0a7e1a81058081b4c0eca09e68369c1f440eca06d2829fc01c41b92083f03e881d94078d086f843b875041a820e8102c086604130205410ca0836040746086f043381f0e0da60b008067c0cc40f220cd101e883e440ac204e104f08638404be1bc107e08080435420d31059081f043dc20f61031882a840e820217010f80144006200cf07e88319410a7076505248392401f700fb042981f0c18821cc106608205409820c4101a0814fc02b507c381d282604374a07c30f4a814fe1d2a06950d4a82ede1a421a810560820ac37aa03d50fbc8375417aa194d0eec832943baa0be5054a815c40e32092105db80f1e1a421a8101e38348435020ac1041586f5407aa1f7906ea82f543bb20ca50eea82f94152a053f04de815cc068209bd0c58823340cdd057382b98113c10ca064b06408110c088e1f150fc086b0419aa05810360826bc1b8202c1007b415ce3e9a1ca9010886da437821b090f74869b4395202110e7480af40ae60e00829fc10b40802053e81e3c0a5411f21c950d50823241f0a0245064a811940f7603c70297c719409cf04010269c38040b2204d3029fc38040a86053f0273814bc0a77053b028d87f843b92013e8297c7cc40016032103e086f041f821f6105908278436c20b610283814bc0ac2051b0d088772407d2050f85fd8140e1a421a810281804fe1a42013f028742fee01d204eb82e48002c064207c10de083f043ec209e10d408230436c20769027542ede3b62086905db813441122019301b78303e1a4208c5060782fec17d60bdb06908188435c20a950046818c417e60d210ea2874b40ade1f8505a283e141a8a044f01a282f8c37821f6100c880f6432aa08650325813bc1902044301208111c3e2a062f04d742fce16660bf285edc658417b60bdf0434830443a220be702e4818c4137a0e0105478008415261bc1020687d8416420a3900c883b84154208ab040680034150e0c2f070081644151600c102c881424178208e1029887a243ec200d505908774403221eb101ec82a3c00420d6104b480a841af20c2705508384432aa0449025080d540142030106b9816f217bf0be705ef81aac182e0c0285efc2f9417be0bc10fb0877440322070b04de83a2439f205d685edc74b40e320f250601c300c0b920be380b0873e412c10beb831281c943fc20beb0eea82f94152a1961070082f8c17221fd10fe4800a40ef60c1504b086f040bca06cd05e080e841f821dd105668733400c209bd05ed40dbe06de06278313866f432c206b70e7c820da0c4f1d110cde40dbe06de1a110e88817240c4d019380c983484152a04f500468051c0b2203bb030bc348416671d1101a240eee17de1f8501dd8348402c209610107c73e406890193849083c640e32196100c98083c16661d1104de42ede176e00ff81a0819be0cde002d0620803bc0cde1f810d60803fc12820581036086d4407020dc100208290402810bb78466801c40c220bb702708638437820201049882c841ec206170010828440d6d056b832c831941c920a490045815ac047f1a81058086f4413cf1a81058086a0413ce0883862086a0411061a8105e880f44047e01028441c220c1c020c410d40808dc047f0ac102d0808fc1b420ac102d0833043f0219a102c0826843a82095100a883204110201d2811bc08dc04561aa100178084c03c60c4100608079c00821f9100ed807fa03c70b9100f18314419821d5106a88154403d508838fa887c0401020f0100c0865441d82058104d081b043a82095101c080544358219a5007786a84110608d70059831041722011300f78010418a201d28059c076c190108d7846b8076e06a208810660835440aa201da84f3c3e440f2209e7005982e441ba200e706208030435021eb9042786a0411b61f810cd080e940b0209a104c086b443452013901c083b9403421ba500b38310401820529008980b6411a60b410e28801043182016b00e54059e35420da105608168402ce0681062080304350208cb0fc8863041166000b00e5c6a04107207c100b880e841f82) (ReplayFast.packedGroup 6 0x1c7012981644030e0a178060815843ba20bd10fd0869c4142e0fb10123808441d720a1105b083954022200210e7a8655431fa07d10fc8825b400ce0bf9070081124152207410f5c8372c1c0203210048816c414d21a450066868040fc61b290ca482ca4123203290e9486d2406921be505f2823240592046503188219418820b9102088792413060d010fe280ab4074209b1018086c04075e03810ec081604330201810f4083c0409020af681d7c0104081201d501d741f8e00d6041086e5c6f0417821e550f38834c439221fc50f2483404155a0dcb03f1876343cca1a1d010e86f940fca0e1d048e8047411fa1c1d0035818c40062014f003081f7c12160ab906f386b4402ca00fd02c0826840d820181053883df43efa043303be806a4370107df826a81f7c12460de7834087874123a1c808491c6b4402ca00fd02c0826840d8201810538810e43efa043303bc806a431a21b8083f1c1f8c1246068106f381f8e188218e50472803941cca0465075281f8c34c90de786f381a043dba0df303408310411d60dcb8d4683104102a07b50ca4807743ba2003100308372c3c7108eb8475837bc0d020deb0493811940a5e039d06268117407da03668297c14bc00620ab9049d826841efa195103be86e0400aa01a90750829c40b021d410203414be00c21dd1059480ca43a521b4901b3437ae1bd6092785f2821943ba20061049381a0412ca195105f681204372a1b808493c268414b20f510493832021bd71c3504ba823241bd609ec8475c715418aa09b500da811543d6a017d0c8e8015410ca018102c080e0400821c4904754379e1bce052f01c5811543652038681c5c0e2c12ce09f281c5c0184029e006b046480b24165203290e9486d2417ca046501b3c21941305052f8318814740592038781c3831040a5e036704f9c27cc1882038b04858647403da09130018871240196053e84f9c3e34356a090b862080d04121606810620827cc188202e3062080f9c12270913007d83a5408ca092e81f3c71240082038106c08160413020f3907408320407260fa5049340b8e3c3a1c1d0018814fc13420a590dbe82e641f520c810f788010405e20bc90120827c213e709b500da8047412fa0031029f827cc389200cb84d08032a12171f99039a87ad43f1a0c4d0432800c40a7e09a1052c82e6419020bc904f840d9e16fa1d7d01b380d041d6a06b50f5a8242a06cf036701c5c3104386a097504f680e2c13e7068104f980b8c1217068105be80df43afa06310e3283a8414e2058100ae86b4436720d7d039c8720205c702e3007dc03ec08ca0c410485807b438ca08650018823ac07020fa902c082684054a0c390d2c810e43d4a033506de815f40ef1090b8485808ec121e004102d28090407cd00fb82168325410ca08eb01c083ea41b02058104d082604054a0a750740836d407261f148171c0b8c1882042d064a87d3400620865007d8310406821ed10da6829040ef206410149810e201f7005700278320407260bc90f8a809443f2a197d079c81604027207788171c119400ca02e3062080d04369a0a4106b28190416ca029384d0862f205c700570027832041f4a1ea484f9c715418aa191d04be805f40c6208650018823ac0702058100c0829c4341209f281c5c712400820fa90ec08268433021a59021c827241b7a02d9057a40d9e1d420a710fdc81604330203810eee801040b4a036681c3c01ac00c2014e86f3c6fd40a5f068105fa86e341b1a1e8d044e8219408ca0031019a831e43cfa0981073e4248e131a0b910491838040d02079d05da82e443402014f0030814bc12ce0de701c383104071607df81198120417020181039c816043671038b81c581e940fbe00310ca8810e416ca07790c6880654370201a90750829c40b021ad10171811941ac907df8fa68219408ca1ca5075240e2e1342016507d48258c366a0c4100b283ea405c600410232872940b4a038a81c3c6ad4070e0c948297c6b5410ba052f04f6813541929052f829781a0408ca04d5033e8117407da1c81043286b440fbe0ea48297c3a54352a1f4d02168635400621c810d688160403020a710dc0827ce03520ea08491c68041246014f841c81f0407420fc100988053c348a1a7d003c4248e00c2092306f9c18c41be5092384918259e1882034106ca878d432ea039d001887ce41b970dcb063c4248e0c620de68129c722438e20c71014082c0400a2038f03188712414920a0307d48094c04b70681062080d041a421a81012d824ae1a421a8104958252e0d02094b012bc34843502090f012b81a041246068101a08259c13e609fb8340831041a421a8104fd82edc052a08f90e4a86a8411920f850122832540ae207190490811940f760647015286694374a05810360826043152066501c083b04074a043f029781f1c09021b81078082e04172a1b95064083aa43aa208a90fca8223e1a3a0d648491c11240ade092304474095e3daa0a810dc287a1416521c35074a83c64124207190471832043d4209d704cb80ad21297076501c7815bc12ce03810ec0836041246094a8495c0b5408ca1bd505ea832941d2a1a95064a82f94152a07190490824ac0eca038f04b38095c0525092b8495803ec13af04490491c095c124500fb84b38265e1582068106208265c18820341007d8275a132f1e7504cb814ce0d020c41029981a041882099b062080d041cea1f9907cc8011413b609d30ea083204100e1cc100778111c12021fd50626876f431620b390e5480d943dd21bc10db4824c41642062b01084266e13360681062080d0410560681062080d04146a1e350039420ae105609a781a0819d434ea00728415c20ac0d02034104d3831040682007302af420ae3d4204c1066086684134201a1063c83b24086a1a350039c310400e604650415879241c9208770ea083a040b0209810152815041b02079f045786d643ab21d990cac87464358a028f049fc772414f908af845783484127e095e8457c1c140ee20049068282a24138a08af0147c0a3c0f5d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1904008772406890c5783e3831ec01120c570627c348406890c57878c8172218cf0c5b066282194161e0c6685ebc316c178f086505e382f5c01820dd1062b8313c161e0c4a85ebc2f5c18860c3784cb8232217af0bd70587c03043ec20989067086f0407421ce102708718407820b0f03d880b843c220e11051880084186e0561026881584181e0c0085dfc04641a5209d50ea687744178202e10e0086f0439c2020106a6869e41dd21c61078880f0419c20a0105df81964071e087f014381d041f5204270dea82eac16fe0bce85dfc2194177e0c41043282f2c07b21b9900c881c8c35d20259012086f54149e046503dd825ec394a058104d18015c009e0cae84d1c03cc1345019f8fb4837a40a9a1ab90df4806e436e205470db4832a436221bc101d087384064204e10e30876843f62019f040c81d94173609970c9c40c9e3f320f99075a83cd4064e05cb032c82dae18820341069086a041cea09850fcc83e640e6a0035075a81ad4071a0f4903a48141413720159042280114366a0f3504a682e1419121b490490815c40e320f190fc682dac118a063105bb81d943c2a032705bd82d9c16ae073e85bdc7f543e120a1b016d81d040d421eb905bd82ecc17460e010dc081c0414060b8a85bdc374434920b7a85bbc1194149a07f5036a82ddc16c6075783b28785401121dbc85b1c2d8c1a4207570fea82e3c052e0f01034081d943c2a0a1b016d81d040d420b930501c1a041a8219810f40806dc00d607c1023083f0404021fc106308085c14061ab505bf82e5a16c70dd103b282d9c3c2a1fd5050d80b6c0e820b7b85bd81f0408c20fc1010087f0418c20a03010b82dfa16ef0b7703b2878543e121fd505b182d5e1c02068100c0865441412058104d0826043b7a1d410d68804e402a20c0900448320411e20a1b05c887fc41a6a075103a087dc401a21eb90f808340439021a01019081f0408c21bc107e0808041a621fc1063087f14043e02170480831340daa0ab903bc4130e064e079902a0830240b02098105048130c3faa18b10ede42d3e0f1a0b490dfa86e34171a198d01a48752407ea038d02b887634169e07d1079882d5c15f61e8d056081d9416850b5780c68392418820d2103b282cec16ad0b4f879882d3c09a6018c85a7c29240eca0b4f059dc7a3415820b4383408348400e61bf505fa8663406920199074c82a64131a0b43027380632054f0415040a83a341a9205490ca4815c40fca0f31015382cec155e0e4905a781efe0fca0fe5031f86a3216770b3b0c86839240f7e09c785398271c14fe0a6f058f8294a14ff0a7f0f0c815241c321919030c868640e92036903548108c08160b2f01f582c7e0b220287053782c8433a20db10fd886f0407420fc10e7080c8409c21b090d028281438c203c10ed0826c41322088d067080b1c180a0b1f016b815241c320e010f0c839a41ad2061903a480da415de0b1b058b816440d220b1301508136c3d520ab103d080a6c053e03090684834043ca219a88153c1f4414920aaf82698643204df06590df282ace1c920a49056bc292c15ae0ae38640875041a8205810cc0806043d0202970dc083c0415c6058f001142b5e1f4a0ad705598163e0d020c41023281eec12f6001303e38243c054a1ba5015c816041302020b0c5487704074a1d51017f810fc3da208a88559c2acc0b1e026f0620806043f0202a502a087c54155e043f015383104052e0f010754875443f2a0db50454873f413020cfc84f1c722434420a2106448088438e20c710244811c411120a810e10821c41292028106108748419a203d102b0813843a6209e10f0686384378203a107e087384040205d1059081f6437b20131070687b840c1a0f6104f1815ac019f0d210d408722434420a210644871c402920c710244811c415020871014087484019e1a81013186a0406ae1a81022480b2c17220a9f0d4080cfc09a20663065282a8c35020f9100d7829de3fc20a978ee480fa41b920391028742a7e3c920601079883e4418ca0a9f02b086554350204d1054b83294149207c701d183ea4084e09a107be81df206af0fd1013583e440c6208c7052480d5c14ee01f303318096c14b503578f2480d5a04c70bd1013186a0402161a8104628252c3c9208c70d408392406ae0fd084a5c231c1296044900158292414ae1a8105808299c3502088305804295e00e20a570700803040b220a73052f86a0415420a6f043f86f043ce2053104988091c148602d30ee881ac406010a438c588230214af0a57000b400ae03e6066305248005e0eca09fa84a5c3f441492094b0d40807cc3542066304958292c002e038f0015818c40d021c49012480e3c149203810ec08109c0b021981053887a0413920a43051f82dfe18820341069086a041706025b06ca816541c6a044d042683614350a1c890e9481a5432ea0921078c81c6408ca0b7f04eb872d40c7f076504cb428fe057e0a3f031f4252e00d6032103e081184138e1bc107e080804194a0b210fe08318408ca001b04a58292c002e038f001580b7e350202df01298068c145e00e305154094e3c9202530515c28ac147f00890f84816f214571e250c58813f204a70253034083854396a06150f7a8789414560ab50143818c41492038f01c0876041b02042702c08660413020181077a824a43d021941074080a5c06061dd1034087e84147e06810690813440dea1b9502b0810a409c21af50de0828cc0d020631012482924071e038107d4876041b02058104d086604130201810d2c810e43d0209c9074080a5c05b203930dc0828ec190203fb0e4081bd41b7a0af4851fc720407f604fd064082e44147e0163050fc74440ac10a2b8294818c41492038f01c0876041b0205810cc08260403021e81074080a5c1e020a2b050f8138413c218e10de083f0404020b210f7083d84042e092b05114094e3fa2006b016d8286c0642083903e0811840d4207410de080e841f8202010f5c82f0436d21e890fb0824c405ea014d0f18827843f820c61010b8087c1756) (ReplayFast.packedGroup 6 0x7ed0fba80ca4194e1a9502328238c0fa6092b06bf4329e3cea1ae906538024c0c2a0c5304cbc265c12e90c5382948314c19070d770641814a4120e0d4b01f68123c10a20b0b0f5c8194c0b02196500ae868a402720bed016c87ce41bda077d0dc042f4e17a61e750d7482f5c0d020c6b00608164418b60aa103a0829bc0d421eb9059c828c418460d6f03b282ad40bda003101c780e041f521d8106c08109c0b0209a10cc082604030204390f4083a04052e0f0102038131c31a21ad5016f81eda18470c2304cb8179a17af065905eb8319c0b22040b00498066c36c201910e3087b841d1203d90de083f040a621e89049882c843f8208650277810ec3ff219c9063780084157601e102688303e181e0c738690831cc18ae0d2100c982fde1a421e75023282fdc1242068101a0827bc0d020c41013b81a84190e05ff078c81c64104e035300558030409420cde8055c02ac1e220c0101708700439c202010670828041c2201110508839e436c20e8906454209e18020bc101708700437821ce1010080f0436220ce10500808441c2202d1001087a44104d05ff82ff83104068208e706df8110c1c02017701018380406421b090f74869b419e61ce88101c6f0416420aa100cd8658438c21ee10de083f0436d21f61059087f0404220191070887a440405017780bb816443d121f610590838441542019b05488703407421e310088839e407121b6100c881a9a02ef1bc101908058438c2019b0550836c41f821a910e4886804315a01768221c110c17fe008f0060834c43aaa1b69059081244392202110e5683d040b920e01045b814b4191a1a010e84820e41cf203a10f1880442011f1bc1070080c8402c2008e85ffc066c381a0c6101d0808040bca046105ff4110e08860e010536832fc095a1c91069886f0436121ee90d36873a2197f1a01019086f041a621c91019e817220887044302e480cf41c020cbf01b287ba437b20efd0de080e841f820d31041c870340dfa0d3f0655432fe3402083901b2832fa1b7f052906df825cc0c6205c9016486cf40b7508e7866283cc4088608e70029817e40b92031b02dd825bc12e703410221816ec0592097303a68790438820dc1011d81b04394a06490cd287e9212df02c9061282b041c92096f03dd80a9413be058106598250a0bff1d4502ff80a14390a0f310473864a4119201b70221c73e40b9101b780db8392412de07bb04ef8110a036f02c902dd803843782016100bbc658412c10c878e968344418221d1102e48321a04ef02770798818c40ade017702e48331405921b3d02dd801fa04ef0277078c81c64036e017b023781a04178a0097056581a0411fe09770ea0829641a8207bb02c0826843302064900c083df43d021c81004081df407921a088237c11bc0d5e053703f7832cc19021d41052c8015c0b0209a102a08716432aa0c41001d8019413fd003b8020831641282003a813bc09dc10ee0e0100608026c1c0206810620811240a6e07ef0640875041a820e81002b816043302098102fc829c43d0209c906c0872040b921d110d9e816ec01c2031b0de080a14390a1f110534869e41dd208c9008083f2433e204330160801043f220645027486584174d0877815286e940b0209810ea080e9432c2040107f0816ec01c200110de083f0407821c6902f082cb40b921d11043b8135c063700e1000886f041f82016102d8829a438d20c6900668084412c20611036b4135e04221af9026b421de3a8a05ff01428721410ee192904648330409820442813bc0b24012e02770237c1a04012e0e4903dd8004c054a07a50cd286e940b0209a103608260402ba1ad1005482e941d8203a50e408020437020f0103be86f243e021da506d28634409b21cc10ea88169408dd027782b78331404ee0681015281e94334a058104d081b043a821ad10d14802a403420ec101c987204010205c907808744437921f010ed283fd41b4a19c9018d8169415aa0433046486aa404221b690e3486f041f8203210e3086a440e350277847f825dc3a820a5906a083a040f76005702c082684330209810324806041e520a7107be87a0413920d810e40802040b92077d0e888682436021f010ed283fd41b4a19c9018d8169400820ad5013b8290408661e41063f823243ff20cf50d5480c04092d0bf78ec286b8417ee0ac70690865840c1e0d21060d4183e0c1e0d2102b78100410020097043282ccc0f420ab102778165c39e20393057982694054a07528599c151416660a6b028482f0436d202110d5480aba0c1f060f000142b1e158e0d210661865841a420abf030b8063c1f8207c1000886a4419b60801030780f14195603448563c6584158e061706908326c1002060f01e2820cc1a42020e8419c20cc3782050905e0834c436d21f61010882cb43d220d2104b080ec40bca06cd066b80e841f82012d01668683435fa0ccd001080d140a5a1af905d782e9a032701930d7082f941242008d0c7a82fbc0bb60591047781aca0bb71d1102e442fbe3a5a0285079282fbc3ec21b6102c88172439f2096102f281b34359a03a107e087384339a0afd0e6682734180a0c0d0c8886c34003a0645008042fbe378208ef8190805840b920e010d0080bf412c10c57831281c940c5a1fe1062b865840d0203410690823bc17de032902ed8172431621cf9042d867220bb705c90c588176c339108ef8477807dc0f36050302328025e382a009706e38099c382a063103248025c3f49026786208025c1046026702d28021a1b8f1fa5042c8015c0725050384de862c4119a05db83d0821940bb5079b83cd811240a06042d02328204a0f37079b01c8810b408ca0dc680fbc07dc110e0d21065b81e6e0a060bc48443c11240a06088701648140a110f088703cd835ca110f0a1d0c58866f203ef01f7044383314024e1cf9027e4221e011205c906908221c068908ef847a867543b0a1f75019486a5408ca0887030a823bc126a050386e48772407d20502862bc240c13ee0c5706908312c05920c438ee4817221897)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4310dbc871e20dbf0e110150800840dbe070682fbc17dc0d260643038780a840dc606db0de080f04004203610db087d8413121bc101d0876840e0f06d90fd081c1c0dfe1af90e3c4190e0c8606e3036d86f0414d203c101ed81b1e0542002107bc810c40d461c79036341a4e11f20ac103498187c0b220657033580d8405a20a310db087d8419c21bc10e70829a41e221fb1034781a0e022201c7069c83de40d05066b83358168c16461bc10470814c43ec20b2105b082a8403c20969032c835e411620bb905588075a0caf06a101418091c18620e79077082d843ec20989067086f0407421ce1033c87ba434f20ee9078881ba433620711053c826c405c20279032f822440cae073b83dc81cea0caf0e39008886ba40cae0bb9043c83684156205a1003c80184059e0a710fdc816043302095101f88074a04e706b90fb483da43b720db903b8816e4357219b902f487884137219e90db8809cc12420f1903b78167c0fe601e50435829240bc60ae7031b421ae0ed20639021e8084410d60fc10e34421ae3dc21b6d045f803b20b3f0e4900f241dbe0fa2076f07f6807940b3e0ae7869083dc4064e1e2082cfc1d940bc60637831b81fa20b7f00d903ac82d6406b20d5902ac805640b7e0a9d02cf401de1a1a029d0e4e814343eca1c750422801dc0b3e0c9c8593c722419120c71023882a0410e202810d4082c9c35020c6502cfc1d94359205e302cf42d3e0f1a199904cc86fd4371a0b8d0cc680d243a9201990f4c83a640d321c7101fa86a641532038d014c826340e320921078c82d3c0cb20ae704358763414920b3b04c5421ae0fa2086b029481f6c0ec70fed015381d8a10d70b3b0ec642ace39320c9905a4812641132009d06a487b540a3209d500a48213401321b1907a487c64077e0493049080a9c0cb21b1d05594278e0e620b190d9882cc40632039b04f1834840ae21b290ca482a2416521b71048c8746406521f890e94835c435c21b49037080d2410d6026f0153c3104054e07ff86208639411ca00e50f8e814641e3a0f9503ca824640ae21e65079881d940ffe07d104e38104a0fff07ff026981c720fff0a4904e3c1a04118a0e4904e381ffa054f02a705a7c1a04169e0c4101a082d6c04bf025f0700815c4094602c705e080b8438020a73014386f0439c202010e4a80f0419c20a01056082a840e8203db0d8e8073c016208528251c128c08560017034083104118a00b1054d83924138e06c3062080d04074e068101a080eac0d02034102a58175411ea19d5005a803d40fda1f75057d82314154e0d210417825d415821e1d03b28269a105f052900f9879243c3a09c7041742bee126a04d303e8878740eca0afb04ba8191e1582007281d5c2c74116a1d0d018e874741d2a046501d5870d40c7e02b481d5c14a4050e0aeb01d581d94094e07bb032380a940f4a19a50dd281604134206c104c0865943152066506f880e041eea1ded02c683b04074a043f05a5870541c020c410690821940aae1dd10700831041a42006104ad8680405ca0b91012c812e4090f043f02434005e002e04e70c8e4005e1e6204e7000b410ae0fa2042b03318134c1e620017861a81474126a054a8331c134c3239042b8058829241537091d008e878741c3a054b82a582a840e8204e7054d810ac03e60663026786b24002e05668215c79243592042b02ef8271c0d020b4704fd80e8c07021d8106c0816043302098100c087a041d020ca30e40808cc16fd0a9b854d86874168e1c6505608279409050a9b844882a6c04f602b703e8868740c4d027b80f9871941582027b03e882fea0a970b210fd88280437821ce1010080c8409c203c10670870040a9600070005868741656060303e882a5c081f1c65056082fee09061a1c854bc1a7c1122062783b28189c0c4a0725031687f84152e042d0ee482fea152f0465054b8780405920d2102078036c08921c190409865840dd6050f0cde4036e01b61dc906e4803a40a4e1b610275806ec12e20137057086844025d040f840087cc43b9203e90287c37240a1d0b2b80a581f441656069f0e3282b040907076500394152e118a054b030181f44090601f30700868041722040f0724824aa09071e49024181a040ace05df04fd80e8c0ac21d81021382f4433021e810e4082e0412550483834f8120c0bbf04d1060780e8c1f5205df0213826841efa077d05c88298a0907196103bd874443df9054b80038052c3c9207d104e34128e3c320e6906b4838640c321a190251828640a9604d28251c02c4099e04a30f548117c359203cf0233837440906049b8680813041d5206a9078086aa4093504838241833043aa2075101f983104141201fa812fc6ca433120b290194874a41a520f31012f814a41582021706b7806cc37ca00830df2801cc16d603a286b7c06cc37ca0d6f0df282d0c176e0d96810bc73143b120d8901648158409c209e10c7086f041f820201059087b841ec20217042986f9204bf08c9012f82bac0756039f06c380f8c16c20bd30462806cc37ca0e0106b78310c1b2601c380e1831ce09a2089106394364e1b26036f02b042f4e059205930df28392417a60d8a86c3c1f4437ca0865008f823141c920d8705698208c054a19a502c081b043a821ad1076080a5c0b8d082381d18208c033d0d8786b78361c17a71be506b78067e0b22019f0607c134411220c0e80cfc067c035705910caa806ac17a6059b0d748318c3ec20ce10de08738438c203c10fd882c3c042d01ab87f6806ac188e0c1504fd80dda033f0be50caa86ba4144e019f0ff0830dc06f7008902e4430de198a0c3701bd82f1c14dd0d8784b58163a16b71f9907cc81cd4006a1fed075a81ad41e921eb503a486d240ae21f8d05ad8361c09a60f8c86c3c231401620e49052482dac138e04c306c342d6e0fa20b5b05b5c3104068201750ff682daa16b70f3105ad823141c920fed0261c130c064f0c4101a080c9c033f019f05dfc380432aa0bbf05e9c2f4c1c02068101a0816440baa08f50cea802d401ea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a81046f879a41182067284a7c1d9413ca023e8083c1d943502010704a78287e3b9208c084a7c253c35020a1f034d80844006e1a8102708158401bf1d1104604287e001608c1019081f0437820fc10db482784143e021084a7c21a4129e1e490005820e40f8203a107e08179413c21fc102b0813441e6200df062080d043502002105fc833e40c221aa104fd82c0401de0437022b87e0433420c2504df8160413420fe101818190412a203810dee8054412c20df90dfc801041d720bdd01a086a04149219fd052083e4411821e510320877240aba0bf907e6800843ee203c10d8086f0401c21e6882bfc033c0afd050782628631406e20945032e869743532009902c2875c43e8a07850222865140c421a2106b8824840ae20507059086f040642000f013587804022a0ae78462826de0c6205b782db83c9438320a4904db86a0415ce04f3001f8317c1c021a81023186a040836065b03d58127c018200cf016d865c4176603268231c29743932089900a4802643e3202c701938118a15cf02750fb483da40a9a0f7103b887564384205e90cf486dc415ce055a84dbc00fc16e70c4101a086a0416e609b704c287e641f32003507a481d240a0a084500228322436920b5f036a81194114e075702614229e0c9208a7032c82daa0b6f09e302db4003e12e2000f04f1c03041a421a810462802c413c60e01069086a0415660681069086a04169e1a810593801dc0b7e0d2101398380401820d21037d838041a42047f06908133c1a4206bf06908303c00660d21072482adc18820d21057f831040ffe0d2105c286614370a03850ec2836140c420c8f03e881d9415ad0c8f852481d94191e0a4b05714323e1ba20d2106478163c152907ff83ff8310406820297062080d04061e0681002f81d940d020341042181a040682099704078380401820c3b0caa8292415b6096b0011430ee1ba20c3b02898323c1a5e0a4902c7806aa0a2719610db087d8413120ce10de080e8439c203210d3c83ba438c203c103d880b8434020f090600800340c9a1bc500a2809e40a2602a68407c1f4415ad099782ea823d433aa19450342802d401ea07ed0fba80a9c1492099702948203c352a0a270caa86a5435d20c828421c2c7438ba0a3503c2822d43a1a1d1d05248210c35020937070086a04191e0e9502328238c002604a704bd80a94334a1ba502c081b041302066506f882d3407020ec101d287bc4069a043f022e827ac1ba20fa5012b81a1a126f0fed0432824dc1ba20bc902558119411c600130152866940b0206c100ae83b0408d504ab874a86ba40956058100ae837c43de207270235c1df400a90937849b83a5435d2046b04238160402720df10e3e87bc41096045d059c822ec032203d900378360c135e0cd503fd401be00de18c103fdc09040ff60c5903cc4210e108606bb07d28283c0b021d410d68862a40702087b043a8258c0c52048b024386b040d820dc10523421ee10f619a50dd281b0413020ec106e080e94087e022f03048354402821cc1042c822a2045f0f01075483304090e0751042c8050200bf1c55062a826d4036a058500c283e740f3a02a7002f40c3e128a043502ca838d4089a04550d4287cd4054e06590caa81d8c1492030f0117825fc06be07eb034a82cfc065e0c4101a0818fc033e19750e5a82b040a65063f8fcc83e64006a1fed026140cbe132e0614814bc26143f320f99001a87fb41d6a06b50f5a80114054e0659052481d8c098507ff8c72823941e3a0f9503ca87674088a0d9d07428167408fa199d043e81ffc0cb20a490f8a80a940f4a19a50dd281604134206c104c086b4431521dc1005483b041b8203a5014b83c04065e099d0f32818fc0339032f829480c0c3882032f0ea88330410a208a8857fc7a74082a081503da81a34376a001504fe87d141e8a1fe503a282ed4076a02a7032c875443f021ac101d2816040d8209810cb286b4402721db507ba877041d820dc10dd280a5c14920681069083c0415fe05cf0232870543f4905cf82e787a5439020bed00fe82f443e0219dd017f81efc0b4e05ab0d54862c40bf20bf90e2681b5c1caa1ca9057a807720daf02110db486f0407820ef90010828c4004206d7037c400ce0fca1ac9001983484082e06e7038c804743cca1f8d03a1824743c3a0e1d024a80454153605eb07008680414c60c01019080a2a0bd705eb01e7817ec1c7a1efd0c588081c01821ca9015e821bc36d202110d54801c40c35086f8de086c243dd21c6101e080d9439d204a101688228434da0b41001086aa409ca086f03cb865840ef50207810387072082f0659020b834840f060d2102c286614030a02a683c1c2dac0f06077f008a80a9a181f0a85005b8248407820f6105c280484330a0f450dc280e143b0a0d850de080804178218e10690802b41c92076505248303c07a6069f07c282b0401fe046704328192a099f1b290ca482ca4123203290e94835c435c21b49037082484099e045f0df28022c1492069704fb829240d020c4103e382b6c033d07c780cf837441f4a046503e3826940f76090f015286694374a02b90240816040d8209810105862a40cca0ec101d2875443702043f045482e54372a00650447411fe3c320e6906b4815241c321919030c868643ae20c8503a48121433120921078c81c64054e0659026786b2408fe03d303a3805a408ce0dd105e48126c1e021d510620806041412074a837dc22140d121a89004287c141e0a07050d8282c14060a1d050682838140a0a19050482804143c0a0a89037d824841e3204cf023b817dc0e561f6104c4833840c0a1bc101d08738404021ee9053483c4407821da104d8803e40f6202e10fd8870140dbe0aa103a081a8408a603d3036381644050602470618823e41cf20ac1021781ee40d1504538229816441c720851036380eca0dbf0659036f823e41582062b045081cec1c72044f022580a5c0d0607328315c38440c5606a10123818ec089e044b014b871e40e5d06df836f822841a121db10434833e40042) (ReplayFast.packedGroup 6 0x196102b08138431c21bc101008035416420a3907b080f7c06aa072b053e8182a112f07710eac8206404bf09e303b1803041a42025f068a80514038a1ec50f8c81214064a0e45028a804840dc2092102008225c0b22075b029382d841f6205530ee487112112f0897029386d8414ee024e81cdc2c640736057f03b3c34840ae21cc503b386ca432920b29048c80ca435c21b4901a486f941492063101b9c0dcc069f0571078c8116e18820341069086a0408b601a7869086a04034e0d210d40816dc0242095903108288435c204cb005280ede1a420b85054c86c64330a0c8507a283814370a1e2101c2876141c420d850d7080edc0f0f0d2101e28132c015f0763012fc38041a42025f0690802bc1a42078701a783484180e0d2102008134c0ebe000b041f8150c0a75083f841f87724189d04d3826983212180f1b290ca482ca4123203290e9486b8436920349060380a9c0cb209e5010d8232415820f31003940d3e3c4204e70db84097e14ba0b49008c82b7405ba0499044c834a4013a0d490f6a8146413aa084d0d8c83d2439ba02c704908097c17820ba1073080b84380206590de080e841f821ce10100816c4140a1c6101e081c443b4209b104c88004436220ce1050086c741e62040102c882d84069e06910125803040b220691077087a4412d202c305a08028404861dc901fe4092e10ca09e5012583b843d221e490f7c87c54078e0c7683b1c34840b22190d040083b140d8a1ac5016281c741f1a0c350c8e81474126a0ac5050c80b24031a092103b18301e343a1be506908334c015a092106038125409a50763878c80a9c0cb2076302c181f4418e6078f009b83cc40fce1fa10dd082f041b4e1bc102d88718407820e8906cd8199a0f1f06250ff081f9c026e1fa103c782f0437421fa1020741e3e37421bc105d080b8438021c6101e083be407421ce1010081e3c1b3704dd006080d840042040f06cd4160e1e62058304f2831cc026d058384f281f9c0b0507638f2481d8c1e6209e5006081f9c3f421dd105e082e8438021bc101d08080438c203c10ed08280401ae0e110f0880a8416820021012e835dc07820ef9001080d840df10d7785d8866f20ec709e503b183cc41aee07e78323871921aef195506bb83104068207e702168219408ca004704d2435de1d1208650125826943e2a04650eb2810b435d20d77061f80644080604ef02c886814140a0a828277c0f64143a1bc1027786aa411c205310f4480354337a1ff90348862c41af20ee1018080b0c3bfa035481dbc09ac100203b703e880f5c0def0d21004480d1207af06310690865541d1200ad043280f5c071e06f70099803041a42065900538333e199e0cf780608340402da0cf70700803041a420ce3069086a040a120bc10070879c41a621b690fb08035416420de5069b8348435020337069086a041a8e1a810f3682a4403361c0d0f708318407420fc10100836b437b20131017a839b413c219e50fe081184016e05470199819b41aae1a6d01d88380435021a7107d886804155a021106b5838441ab60e11078c823541ace1a8105d8823021a8f0b85054c866141e8a1b850f1080e143b0a0e2106c2828841a8e0e010060815843a6209e101d083f041b5a07c10f7081bba1a8f0bd100568279401820d210e0c87cb43f2204a104888351c1d5a063102a280d141002195d068d40cde112203370690834ec1a8602110e88830041e320344819bc288403361ee107e087f04016e0337006f4338e37820321004887184078200b702c58680419c6062105a08244406b50cf78cb8833dc1c0200c1066386f04064200910e3081bbe1682091103774333e1a4206210e0c80304199e1bc101908024438c20b41048887d041c0206ef8d0080d6e0822086d06274029e18e600a68099c04cc18820d2106398092c0ac20bd101ad81bbc152a046502d780e5c1aa6025901208296400ae023b00798268438b20c5880d3c2a14016e03c10fe086f041f820bc103e08069c350200cf069086c64190a0e050d7080b5c09970d2104f180f12019f092100a48122411121d21016b8033a08b700dd04a2810d40b2a084d0d0c87414337205590e3a83614350a1c890e9481c641242045b04f1872d208b70a4905af81a5408ca045b0ed887c24011219550265837f400360c4101a08028c0a3e086501eb80e3c0496019f00f9825aa033f1e4900cf81b2a00370bc105d080b8438021bc101d087384040203210e3080f040e220ce10500801ac0336034f000d82a840d4200eb01eb80e3c0496096b84b580e4c3a820d4102c086604137a05410ca08119419cf0ce70044817f40085096b84b58096a0aff0221024482224384209490610874840afe0107808381dae350200cf84f183f42020f1a810444834ce1fa20d210d408722414420c890110871c402920c710244811c415021c2104388252405020c210e9083e440f220d330d408041c019e0659079881dac35020c650d408237c0a4608bf04f2808fc1b92089f0d40816cc3782050905e0803843d120b2106f280d8c0b221aa90108802ec3502055d046040d8e1182055d0f34865740cbd089f818882194113e1a810d5080d8c3e2a08c10eb28157401860183028482f0401aa0de5032f8164400e207cf05e08038407060b1083e7c084400160bb1041c81f0407420fc10faa83d543f820c05001081f3c01820c3301aa8128416a901838de080c8400160c0100c18398432ba0b1100ab422fe117e03e9015f8363c001508df86528119411be07c3053b816440a2e000b030080c84107207c100b881184378203a107e0873840402050905e0803843d120b2106f28053417b209e10fe08793418c20bab02b083f843cd2071704f3819da0f8707c3039b41dae3c92076b053b8145a0ed7076b043381f0e350207c28083c0b5402aa0c6506528041c11220f3104a781e9c0eca1a81050f86a04013e032b04f3c279413cd094f8f248002c3aba032103e086f041f8200e10f2a814c436d21fc104a78372400e2195d0108801e40eca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b49037080d2412420c430303c18740c0e02d504fb863d437ca09e504328215c0ade0cc506d18175c11250da384488175c1b45060781cd874b40ade1c850798823240c0e089102eb806fc378201b3027f8792437ca076504fd803fc0ed600e1000886f041f8204e101e0817840295076b8ce4865743cd1060783038175e0aba05c88303c181c3c9201b30df281d9413f61ae902eb40dee0592037b063dc278c18f50d638d1082884191202210e388052418e2048902388222415021c2104388252405020c210e908161c020e08c70283805541ac61a810044823021ac70d6301a7c6a041f2203738318829240c2706130d4080dcc1a421a810694805243632034f0d8e40dce0966048901b9824520c270115069086a040c421a2101a7835c20007044904f18000c112f0719078c8141e01820d210d408141c07371a8101cd8225c1c020d2103e88184c3502076b070083484350209250592822241c0a19050544824841b561a9c83b5c1dac0f0e092100138097c198a0e2503d14009e3a4a1b590eac876643a3200c1001381e8e04be012506d581e8a004f00d9074c81d6416b2035902ac805643cb20a3d011e81f1413c61ac5001380f7c3ec21bc1027081584127d076b83b5834ca0c27061306cf834841036092104458054c03660173013f4367e124a0b250702864141512092100b9c36ac02e50897844b8348435020d9f070083484350202c7069080c5c350200b7008780f043f821bc107e082f040f82074f069082484170a0a990cc2832141e8a0e050dc287884070a1d85071086b8404d60801022d40c5e062e1a8106448088438e20c710244811c411120a810e10821c405020c210e90809ac08b60f90818bc0c5c01820d21057380edc1b561e1d0ec681f94123a011d0fc687994122a0c9d00f286a7404d6045b0d0e42b9e1b8a01c50f6280a64030a048503a287a141d0a06850d428048415ce04f70162826dc09290ae7824a82b9c14f503178d948662432920a89059486dc4123203290fc4874a435c21b49037080d2437ca0317031280e440b6e02c8818bc0c5c15ce02c8818bc0c5c0e3e01c301758349c0182096d018986f0438c20f1101e0802fc185e0bbf020f4349e1a4e0aa103a080c1c38c203c1061582efc05f501c3832c879b403361c610f7082efc37820fc1007082784080201c28163c726416920d29004e835243daa051904ea80524109a1b190f8c80b1c12420bc107308700437820fc101008718435220a0100cd82a84363a07d7003182b9c142507d7831280e440b6e0ac486cfc03641d321d2503ac86d6416b203590eac835643b32094904ac805643cb21d1904908367c358a045b8318812ce1a421a810259834843502045b0d4081f5c35020b8706908231c03ca01df064e86f940ae20cd305af8246c05b600890f7e4077e35c20571066980eda0faf07d701b9c348406e601de822dc22241c0a0a89078c815c408b61a9c8259c252412b20373054e4225e020e08970060877141b8a0125012f4225e112e0d21070281e1e1a42012104ac81e1a112f08970700872641932025f07124225e1242089700248766404be1924844bc225c09660705038182a22096704b3012f802bc0cd207028259c6d643a3207038381812cc338a09e304e2412ce0ec609e303e2812ca0e0700c10381812ce09660dab834080d041b560db7034082e0c1c0200c1015d8046c09ce04490675827940ac60d0d000c871d405de018b0e0c8189407220b7307624158e0ac6068101a08255c06160e010734875a434320c9f0462818c4034d030b81358246c06160a1b051b80b6a06170625004480d3c33790957847a867540c321a75029a8255c04d6063105af86a5408ca091b0185824ac3c9203930ea0835041d0205810cc082604054a05410ca0836041bae0ddb01c780dac008609d50194824841e320ddf06738378a1257092b01518238c12560dce82b1c3dc4357205630362818c408b50ceb82a4836e4393a026b05af8246c05b6008900fe4139e04be1cb507f28185409ce076304db4046e3a921e99034c8046c04be1ef4808dc09ac02360ceb050d828de12360a368675c33ac115602da8675c33ac05b5011b804486ff205770885034486a240332070503b880c1400921d050282804143c0a09e5015d8046c136e09c4815dc671413c609c5015d8792438320f3103b2835ec1b8601970fb08178437820fc101e0828b406aa0aa103a0828c41672002103dc80a8410a20073047c42e0e14aa1e190e2a831541dba0fad0782876e4053a0b83012f838521707026b0c8e829240c620b5f05c18792405ee08fb016d436de32320b0502dc87d941b6e025f04ce436de04d60b5f06db8022417f90dab858e81ae4346a0c5d011a83864360a0f950286820d41b56025f015a436ae04d60dab0135830d40c620b5f06d7836de123602db816d836dc1396018b050d81a840e820c01003587f440642083903e08118415d61bc101d083f0404021b69049880bd4029a1e310fe0831841b660bab010f8071c142d04b38d4e81e8e04be1a148381c03641d32075905ac80d640ab20159051e808f40f8a07030200824fe127e04d10448803040f460d210e0c812cc32c21b610fb0826240bc20ce10de080e841f821ce10190829a4340a0a05077480f0433621da10d48828b405c21fb10609838040182057703bb83d641f8a1bc50e7c829f218270c130700803041eb20fc503e28278c0f150c1386098380401820d2103638149c0ec7076305e241b1e35121f050702804143c0a035503a082a840d8e065e8609c2314099609e30318867143dea1e150e5a83854056a0fe504ce8304c182a1a15052480c9c3c92039303e582fda09671b290ca482a24165209190e8c874a435c21b4901a4812cc015f0cc504f1802ba096704b305dfc7d840bc20ce10de083f0439c203210e3086a443f62019b05508018c3c92071f016486f940c620a4905df41c0e080207030013c2244153a0f31001381d9413ca06a3032380a520e07070301efc2d8436c2) (ReplayFast.packedGroup 5 0x12b03c9802dc055a1a9101d083f0433620a7904d8871a41abe060701ff419ee063e012b033d838040c0e05610d9e8744410e600c1030382d4a1a5700b701e083d843782020105e08238401c20d310c70872441a560e01030382c0a1a570d2b02c88181c0bdd058b832c874f40b161ead0148829b418161c610f70833dc37820fc1028482f041a6205d104f0867943f82012d06658181c11221ead01d88380419e60591018487ac435020d090d54833e410d20b010010805a419fe0ead070086a040b220d07006086a0400d61a8106918324c061a1ca10248834c4055a1a910de080e841f8203210d84876841b621cad016880c240ffa04e100b0833ea192708c100958324c1c020d030e48814b4340203210de08342a192702110db48324c38d1006b8f24801ac0f760321041c805c408c21bc101d08738404020d310eaa86da416420131073883184042200cd045b81a0418821a8106878742438a20bd1040f8048c118200410640801943f4a02a50d7c8160436f20c69011686b44120207010616819f4390108b7845b80c3439421d5d003580c840f821bc107e081744164219e503fe872b405a20308845bc2d0419421cad049687f14116e08c083b3c041c0ece09f704818334c112e000b025740dee3652194905948246406521d210d7086d240692076701bd8002e1a42000b0303c6a040c0e09488005c358c0c5a0a85005b824840a0e03c10fe082e141532198507a283814370a03850ec286b8437820fc10669803840f82000b01b9c348410020373063d4002e0016081107008348409c6034481bdc10040b250763831280cc40c5a0d6303e881d8c3502049301c880dec1a420903037b8184c09271a8102bd808820c271b290ca482ca412321b4901a48184c059106f7844b81bdc1001037b8644871c418e204710540821c40502061307c841d8e020e0c7b020081d8a000703190542815bc0b0e000306b1c348435020d6301bd8124c077e050681bdc0dec00b70d2106428225c3311037b81bd815ee1a420121044b81b8206f7037b0303c348412b208970e8c40dee06f60d21030383484112e0e050f10818840af506078d948652415120b290db88246406521f890e94835c435c21b4901a48181c0b2702c902c98278c19890593831883c940b26061281bdc18940e4a050701598240c06f60d21044b82e141532198507a283814370a1e2101c28361400b606f7837b8132a00b7080101c880f1400b6039b054281c940af70d21044b82e141532198507a286e14070a1d850710836140c3a057b069082004099606310d64802940965057b82bd834840a0e02d504fb8334c13ca0865025f87cc40ba60e0100608325c0c9e0d21026882fdc02fd064f82b081384378200e10698820440c9e0659066781b3a0ba7089102e98380408f600e1000887bb437820fc10e70812341cc21c6902f080db406760e01006081964199e04fa81bdc0dec1a421b290ca482a2416521b71048c8746406521f890e94835c435c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b024440d1e068e0d2102bd86a04191202210e38831c408e20a81043880a043a420107046381e44069d057b82bd815c4398a09030d9486524165209190d7086d240692059281a3c6a04068e0d210d4082e141532198507a286e14070a1d8505108334c0016040101b940d1e068e089700aa8322438e20c71023882a043842087101408308418ca0ca501a787cc413ca0e0103038162c350206070190820e40f8204610de080e841f820201069882c843c621fc10630802dc033604910e48823040182060703c9864b4067a0b410da080c34395a0111073c82ec41a261a810190834ac1a061a810655434ae04221c6907e086a4419570cab04604162e0b160d2b0303801ec00fe0ac3033d8181c063e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11f06908000c112f0897028380b540566032303b18348435020493002d80dec1a420493002d81d9c09260347044bc6a0411120d2107028225c1511034781a38016e3502) (ReplayFast.packedGroup 0 0x112f0897018c82a140ade058706b18112413c6)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x20000, 0x800000000800202000000000800401002000000002020020000000000010008, 0x800000000800102000000000800401002000000002020020080000000010008, 0x800000000800102000000000800401002000000002020020040000000010008, 0x400000000000000000000000000000000000000000000000000000000000000, 0x4]
private def outputSlots : List Nat := [0, 175, 1365, 1099, 2046, 4094]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    ∀ c ∈ certifiedSet, Valid f c := by
  intro c hc
  have hg : ReplayFast.Good4 f bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m extraU0 extraU1 extraU2 extraU3))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8)) (b8 : f 8 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17] := by
    by_contra hno
    have : (neg 8).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 17).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 8) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b8 : assign p 8 = true := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b8


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 65, 77, 85, 121, 132, 142, 155, 193, 201, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 215 ||| 2 ^ 251).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h65, h77, h85, h121, h132, h142, h155, h193, h201, h215, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R3.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b1 b8 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125


namespace Packed313Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 85, 121, 132, 142, 155, 193, 200, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 215 ||| 2 ^ 251).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h55, h65, h77, h85, h121, h132, h142, h155, h193, h200, h215, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

end Packed313Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L2Proof : Packed313Bank.R4.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L2Data.block (assign p) result b1 b8 b27 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125


namespace Packed313Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 85, 121, 132, 142, 155, 193, 200, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 215 ||| 2 ^ 251).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h54, h65, h77, h85, h121, h132, h142, h155, h193, h200, h215, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

end Packed313Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L3Proof : Packed313Bank.R4.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L3Data.block (assign p) result b1 b8 b27 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125


namespace Packed313Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 125)) (b125 : f 125 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [250] := by
    by_contra hno
    have : (pos 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 250).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 250/2=125 by decide, show 250%2=0 by decide] at ek; simp [b125] at ek

end Packed313Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L4Proof : Packed313Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (pos 125) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b125 : assign p 125 = false := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, false, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L4Data.block (assign p) result b125


namespace Packed313Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 1)) (b1 : f 1 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [2] := by
    by_contra hno
    have : (pos 1).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 2).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 2/2=1 by decide, show 2%2=0 by decide] at ek; simp [b1] at ek

end Packed313Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L5Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (pos 1) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b1 : assign p 1 = false := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, true, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L5Data.block (assign p) result b1


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed313Bank.R0.main (Packed313Bank.R1.main Packed313Bank.L0Proof (Packed313Bank.R2.main (Packed313Bank.R3.main Packed313Bank.L1Proof (Packed313Bank.R4.main Packed313Bank.L2Proof Packed313Bank.L3Proof)) Packed313Bank.L4Proof)) Packed313Bank.L5Proof)
