import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,false,true),(7,true,true),(48,true,true),(31,false,true),(31,true,true),(55,true,true),(42,false,false),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(7,true,true),(48,true,true),(31,false,true),(31,true,true),(55,true,true),(42,false,false),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 110510650499207) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 118480929112868742923075716) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 44531361898509) (leaf 44532435656713))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 31338833158153) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063))) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 130572843752768134553338000)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 1482805))) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 99135754491495030974873608) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59929625501773))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827939107644646129676) (leaf 112713566560397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 114912858317001) (leaf 123709085573325)))))) (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 123709085524113) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1777753) (leaf 66526426865689))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 68725718556701) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 61029942616163) (.fork (leaf 65428391780451) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 135805190037703) (.fork (leaf 1908841) (leaf 66528037642343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4243789)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4325721))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4473223))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506033)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4555201) (.fork (leaf 4473285) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424157) (leaf 4489693))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 100067101294636))) (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 117659287601196) (leaf 15771992108)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 12550783022)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 15772008494) (.fork (leaf 136351119769646) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14362001467))))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14227955796)) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217805837)) (.fork (leaf 95118293049477) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 101715094462601) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 56628540203047) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 59926403915789) (.fork (leaf 90673421238059478307651596) (leaf 130303739076749))) (.fork (leaf 131404458746027) (.fork (leaf 62126769446957) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661720085) (leaf 93091568007182266614972436))) (.fork (leaf 103915996995733) (.fork (leaf 131781917195880447467733140) (leaf 65425170161687))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 132386453874649108426571926)) (.fork (leaf 67623924883483) (.fork (leaf 96114251522628260181950494) (leaf 4362575921)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362477601) (leaf 54430590853123))) (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 125908377247941)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 137221566992414602499211398)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 61028197523471) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 102762974726248130400632852) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 1810525)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 123710025212113) (leaf 16309379299))) (.fork (leaf 59930162520133) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 131407143526599) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 62129454243913) (leaf 62129454227529))) (.fork (leaf 66528037642313) (.fork (leaf 147497805479605312215908520) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 148707174052606756505026764) (leaf 62129856700463))) (.fork (leaf 139104664461525) (.fork (leaf 66528440393785) (leaf 8389615675)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 139105067180253) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 4260127) (leaf 4358441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4227397)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4260169)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4407687)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4489675) (.fork (leaf 4489679) (leaf 4407763)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4440541) (leaf 4440547))) (.fork (leaf 4506089) (.fork (leaf 4407799) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4489727)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 548875)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 14227767307) (.fork (leaf 286739) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 109961363914776)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 745507) (.fork (leaf 942115) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 109962840309806))) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (.fork (leaf 109963242962996) (leaf 109963377180726)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 745539) (leaf 942147))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 123159530176596))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨extraU1, (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x360fd683eb40f58375b05d601d6876b41b580b5b826b006b43d5a0eac06ad86ab02ab40558395bc1958095a08ad00560f96c1e580e5a1b2d05960196e1d2c0d2d0296824b004b61e2c0e2d03160d16f828b008b4385a0c2c042d820b000b43f9a0fcc07cdc3798179a03cd0ee606e6c0b98339a09cc01cde1ecc0ecd036686b302b3602cc1ccd066681330233700660fa683d340e98369b05a601a6875303537e054c094d00a6879303936064c1a4d0526809307137062602268213400983f1b07c603c686e302e3780e3076341b1a058c098d806307a341d1a068c1a8dc1518051a1c8d06460246c1118011a1f0c0f0df03860d8682c3406183a1b068602868243402183c1b838301834341a0a0c020d8703030340818101bc00183fea0ff503fa0dfac17e807ea1df40df5c0be833ea09f500fa0f7ac1de80dea1af40af5fc05e839ea0cf5027a047ac01e83eea0f7503ba0dbae0b7403750eba835d015d6097401750f3a073af033a0d3a829d404e838eb063a023a821d400e83f6b83ed01ed4376a0bb403b5876d036d40b68136be01b41eb5075a81ad06ad60ab402b50e5a832d012d7045a005a87cd41e680e6b0d9a059a80cd074d7834d014d4126a01341e35838d018d43468146b808d070d4186a04340835800d07f541fa80fabf0dea05ea80f543ba81bab02ea0cea8275403a83dab83b501b5435aa0ad402d587350335409a811abc01a83eaa0f5503aa0daac16a806aa1d5506aa02aae095401550f2a8395019561a540a55012a0e2af83150115410aa00541f9583e501e54372a0b940395c3b281b2a059504ca00cac3d281d2a06941a95e0a9402950e4a832501256089400950f8a078ae07141b15058a80c5074560d140515048a008aff0f0a070a818543428142b010a0e0a830540828102b800507f941fca07e41be582f900f943bc81bcbc0bc833ca09e500f20f72c1dc80dca1ae505720172e1ce40ce502728239003961f640f6503b20db2f82d900d943aca0d6405658259005943cca0e640665c34c814ca02650e320632c08c810ca00641fa5e0fa407a50dd282e900e961da40da502d204d2e01a41ea5075281a906a960aa402a50e520652fc0948114a00a50f920792c0e48364a0b2501920e92e0d24052504928049078960e2406250d120512f01120e12830940848104b00120fe283f140f88378b82f100f143b8a0dc405c586710271403883d8be0ec406c50d6282b100b161cc40cc502628231003170fa207a281d143688168b01a20ea28351015178251005143c8a0e4406458691029140488388b831101114108a00441f8583e101e143708170bf80e1076141b0a05840985806107a141d0a06841a85c1508050a1c8506420242c1108010a1f040f05e07041b05058280c1074160d040505048280410781707020302868141408040b0e020602810102017c00083ff20ff903fc0dfcc17f007f21df906fc02fce19f809f900fc87be03be606f81af9057c017cf0e7c067c813e411f001f30fbc07bc81de06de705bc01bc875e41af00af304bc00bc879e039e7e06781a79053c809e071e60c780479043c801e07ee707dc03dc86ee4177007730edc06dc816e026e7806e07ae41d7206b81ab982ae00ae439720cb804b9c117001721f39079c039cc3670167203381d39f069c029c824e402703c73071c031c868e414700473870e030e408720838003987f603f640fb037b3c17b007b21dd906ec02ecc33b013b201d81ed9c1db00db21ad9056c016cc39b019b204d808d9ff006c0fac83d640eb036b305ac01ac875641ab00ab38256005643cb20e58065986960296404b038b3c18b008b20859002c0fccc1f300f321b9905cc01cce1d980d9902cc8266006661e980e99034c0d4cf82a600a6439320c9804998226002643e320f180719c3630163203190e8c068cc0a30123201181e19e0e1806190d0c8286008661c180c19020c040ce00181fe907f481fa06fa60be803e90ef406f4fc0bd033d209e900f40f74c1dd00dd21ae905740174e1ce80ce90274823a003a61f680f6903b40db4f05b401b4875a41ad00ad304b400b4879a41cd00cd3869a029a404d21c680c69811a021a400d03f53e0fa807a90dd482ea00ea61da80da902d4826a006a70f54075481aa43550155301540e54832a012a7822a002a43e520f28072986ca02ca406503a53834a014a4125201281e29838a018a434501453f808a070a4185204280829800a07f241f9207c81bc9c179007921dc906e402e4c3390139201c81ec9e0ec806c90d6482b200b261cc80cc902648232003270fa407a481d243690169301a40ea4835201527c129002921e4907240324c3490149202490e240624e04480849002487e203e2607881b8905c401c4f0ec406c481624131003130f44074481a206a270544014487224191009130444004487c203c27e07081b09058480c2074260d08050904848042078270704030486824141004130e040604810202027800207fc41fe207f01bf182fc00fc43be20df005f1c33e013e201f10f780778c0de035e20af002f1f0e780678813c411e001e30fb807b881dc436e016e380dc075c41ae205700971805c079c41ce00ce3c34e014e202710e380638c08e010e200701fb1c1f600f621bb105d801d8c3b601b6205b009b1fe01b01eb1075881ac06ac60ab002b10e58832c012c70458005887cc41e600e630d98059880cc074c7834c014c4126201301e31838c018c434620a300231c38601862043104180018c3fa01fa207d01bd1f05e801e8877441ba00ba30ce804e8807443da01da381b406b4415a202d01cd183340134411a001a3c3ea01ea207510da805a8c06a03aa20d500551c12a002a21e5107280328c34a014a202501c51f83140114410a200501f9183e401e4437220b900391c3b201b22059104c800c8c3d201d2206901a91e0a9002910e48832401246089000910f8883c401c470d88058880c443a201a2302880488804407847c1c200c221a1105080108c38201822041104080008e1fe00fe103f086f802f8603e01de106f002f0f0cf004f0807843dc01dc303700d7082b800b870e7006708138411c001c30fb007b081d806d87f05b001b0875841ac00ac304b000b0879841cc00cc386980298404c21c600c6181180218400c03f43c1f400f421ba105d001d0c3b401b4205a104d000d0e1ea00ea1035086a802a8602a01ca106500250f8228002843e420f20072186c802c8406421d200d21c0a40124201210f100710c0c4034420a200221e1c200c2102108208000861fc00fc103e00de0e0bc003c10ee083700170609c001c10f600760fc0d8035820ac101600e60c1980098208c100600fa0e0f4007410da082d000d061d400d4102a004a0f00a00f20839040c8034830520012087104188008838210001043f020f80078186e002e0407003b03e0d80058104c0806007a060e8006810d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb10b5882c8a6a5308cb061c494a62fca08830621827ac2fd60973067985e2c3d562871042a4a8a614261ecb06e5825cc19e609eb074d894c270530a1305698299440530be3051c8246c12e61eca93e4c5f241baa2e610b9d4cf2617861f9291e4c284c2f160c4b04b985bcc13d6091b04cd8310c17c62ec9844182b4c3f2526c9857885b2275930c431564c39e4107132c99600837524593096306f14f3263dca09629664c7b9413e134c985c482f942e2a16c905148374a4193170315a48246c12e61fcb04ac87de256930a1306f182f8c127a08630fbc87f2c1056097305b98e624193639b09724c284c1ce6177304b987dcc12363989054d8b6c25893097307394d1265ce20d089224cee24147a0de3048d87c6c12e616f30bc582e2c67113b899fd8899c467132871058448e263f26086305994b626135208549ac4c2e0419e216c89cc4c27ac12360c43051e8378a7d130a1316448310c147a0d0306f18ca263f26091b1e44c25cc11352c898509827ac17d609730fb98226c16361f9304318378a6e131ea9047c49c2614260e730bb9825cc3ee609eb048d82a6c18860de3049987e4a62130a131804825cc2f16089b143887e4c1612098b05c587dcc2de60beb0f8d8310c12660de29804c284c151609eb048d82c2418860de31438824cc18963df18fc985bcc133535f18bf28220c43e139f196988284a53e317c318f8c7f0c2f6121f1847c87f2c1056097305b9827ac12360e6b06218f3c617c62cf18bae8327269e30a130bae8270c3f2630f18bf28220c188608f904f589dc612e61fca9db8c284c2f16084b0625825cc3ee616f304f58246c12d6099b1198485c611f23e71845c828e25ce329b10b81899c614260a8b04c582e2c12e61f730b798226c17d61f1b1ed84a1c6171208e90bb485b227f630a130bc58312c12e616f304f58246c13363db186218b6c61bc60be304318e6c611a61f9294d8c2a2c73220b8b181885bcc2eba1f1b05f14eac617120a130614828a410aa17e50fc98270c6dc138b18509839cc2ee60af304b987dcc2de609eb048d82a6c16d6233185f1832745a63175d04e1894c618863931844187e4a52631789070987c1c110e085b052d85cec13760927052389904580216ed043687eb42f9226210ba94c0c614260a8b04c582e2c12e61f730b79829ac11360beb0f8d8327418860be304418a74613861f9298e8c2e241516091b058482f8c11d217c30b648327445a3084b1e68c7dcc12d52cd184c587dcc2d5524d1840087e841cc20b809868c30041bda08b50f9a85d041aba1fb505d0832f41ae923518600837b4116a1f350ba08357413420da106ba85cf41bf20bf90502824e274a316f305854a9461002177305658f14670420b809628c26b412513451870987eb4106617f49428c29ac19393051852682b3240a30ded045a82dd412ea3e91045e8357257230a0b0585825cc2de60a6b044d87fac6c413991864e8a64612e60a6a98c8c310c43233011058d4fa461bda0b7504ba87b74181a0df49548c5f446523098b1148c7dcc12153c9192488346a59230973048d4d24612e60b2a9248c2dcc3f5538918501828ca512308b505da825d241231f731f88c2b2c10712f1184a3827b26e2309ed0fd68ff827623095b049d4ac461c26173b055d8216c2eb61ffb062387c9c1baa09ed0f7687eb45ac12e118bc4825a46ac20dd50fd68281c13da175b06a34b046193a09fd06a1490461872381186a182b2c60231f7305f5480466d0217c89ff0c35b42ea52fe18bc48384c11760c07072382c9c74c217c90f76825a42eda0dd514f0c30cc2ea531e1843c827b47dc32821073d4bb86180e0dd49b70c7bf41ba526e18bc48384c3db60ddb042d8356c2e76092704a385f242ea6176d0f764838618020ded061a838d42d3e086d04f688e8413e92361852d8221a7ac317c10ba04b586156617529ab0c5e241c26176d04b485d4c1baa09271730c216c3ff5366184ad8391a4cc3176d0ba94e9861c8e0b271600827b244c30ded0ba38309c1aba24618ff187cf418252861853d8216c16f520618539836fa7f43080105c48378417c20dd09dd0c284c4b0235c106a148e86504208869ed0c2e2414261f93044d8266c12e616f306758312c10061f110b6449a8612d61f73054d4aa8650421eba9950c275458020ced1650c249c6943085b0623492861ada0a830b864a28614260e1304818220c2e1a1f9306b687d4c2ea52b218509839cc4a4229c09e90c284c2f163cc11290c25cc1afa0b7d1a804c4861bda1edd0bee8304a5c4317e50bbc4d8864b022fc09310c34541ad13a2184008d0041711322184bc820e244430a390f9c830e25843080105408345c5f813821872c820e250430a5b05234c08614b60afa9010c216c3f36174097e0c284c67820b7d12e08b6043f2533c185098290c12860d7d1ae0c36cc3f2525c1850982df4468129c18509839cc2ee60af304b987dcc2de609eb054d82dac6e8122c19e2085b2279830a130bc58212c189609730fb985bcc13d6096b04cd8dd064b021f9306d98b604128623418b81832727a830b890fff8207c177e16c89ca0c2db42f9129418fe883304187121418f76827b45c830b6d043685f224c8317890f74837a42f91324185c489e0414253c418fb4829442fa134418674824443fa13841851d824ec10b6095b04938391c6f032c010f7649e061d2609930b644ae0617120a130fa4823243f252d8186d987bf41a85258184d98220c12852981873885d0263030dad05c6827b27d030b7306f54ba06147217789b40c216c2e752681864e82e0416d616f3057948a0613fa0cf49e40c5ca413d92c8185938b0047e01248186008396c127617410bf8826227e0309db045d8391c186208310bc487bb413da0e690f9485f226a0309eb052149406144a1fbd061c4a40610ca0dc5042a4840618020e5b049d826241b1217f11500c29c42e8132018ffc82de2440317e50441833e25803300107094d006170216c90bb987dcc109530018fd9831cc2ea5) (ReplayFast.packedGroup 6 0x9270403899046591207586bc89ee45f6b1f730485827424f6b08550b5587dcc13160b1b0b8482f8c6a8a0e8d0f9882ac43d86088d068785c3c185a3d44935ac2e24142617150614839942e12303505454d2d617123d3505f18246c3e3609730b7985e2c3f960b8b0b6482c2417ca1ea905bc4f4d617120a131e1a85c241516098b04b987dcc2f161fcb044d85aac2d920be50bbc8bb2410a93c3585098c55441aa171506428df54606b09730fe58226c726217789beac2e2414260a0b054587cac13d60b0904b28eb543f260c9b04cd82dcc2de6082b062582de44dab1ea90b644eb5617120883062185de41572082b05b987e2c71ab16c9146ac7aa413a130d5851985d4a41ab0a1311aa87e4c2fca0883042a85de44ee20caa91aac2e241136099b04b985bcc19560c4b1b324c55614260dc3056982f0c4aca17b0932ac200417120a1318428e6541d020be10bf08305c10920c9d17388d7c414d6096b0b84825cc3ee6170b048d82a6c17c61f9306e189656178617b09ccacca54532b0801050982e041ce638b104b9835f416fa09eb06214ca5610020b89050987ffc3faa083504738235c19de179f062f8397c12be175f161287b0c71ca3fe513a2825cc11361f930bf28d05410aa0c290fd2831942e120e8b06c582dcc19e60b4b0b6582e6418713415855585aac16e61f73060d8262c56893fe585098234c1cca0dc3066987a7c185a26e505c487cc410523d45054f82bd42f560b73066582aac1bd624e49372c5c2413160d8b0fb9833cc2d560beb0b6589396759208549c72c2e2414263a6506e182b4c178625650bd885c241516098b04b987dcc2f1616ab1b32495961712170b0f85825cc16e6178b05558d9962d920be5042a4e99617120a1317d287e4c1136099b04b985bcc1516091b062582c245e8a0de297d2c2e242fca08831b5285c241516098b04b987dcc2f161ecb0fe585aac17d616c9042a88894188536a59452825cc11961f2b0655827ac10aa0c4306428259419720c389452c2e242f161ecb0fe585b24524a252906218c42417d61ea90fb9823e415960a390b9c830e2524b0b891112821542d561f7304c582b2c16121ea91110823e2444b3e710528823e2584b0b89050982f8c12360d1b058d87c6c46d2097305b987dcc2de6088b0bc587b2c3f96089b0f8587eac2d560beb05c582c24518a16c905f287aa410aa2cc50fc98220c42e20c429662c284c13a6086505a685ec2518b0b890fc4830a45cb13f459564821525e8b16c905788eee24e8b0a8b040d8ad162e120ab1065882c8a7a8b173506d6881626a8b0a131a228b9141a86258104698b1e45d092e4585c482fac3fd61f730b798262c16161709041487f42688b0b8913c28960413d61feb04b985bcc2f160b0b116049e1617120a131742825cc2f16089b0b6487e4c17ca3c4105698342c10aa0cf30f554ba1614260a0b0655827ac2fa23c410fe88350c12860d7904698215415723da09842c7ffc111a2b05138285e3418bd270584008ac8417012b05840083a0460d1230585f685fb43fda081d060e8a5a43e7e29b11c5882c242e1225f915028efa45b712a05840082e24160216f1187c830a467f20be3048d8346c1636097305b987dcc11360b9b0b558eac267f309c30bae89e644a523bb906f1497e610020b89046e82f8c12360d1b058d825cc16e61f73044d82e6c121616ab1d588c3e417020de105f08274261f308010580833c449d12f798fcd8396c10b6095b062382c9c6f012379851c8c8027af3080105c48284c53620b090b84822c42d8224e90f5482bc468f2175d0f7e8f3a417c635f119444b1e679121f929a3ccab641386279906f18eee411060c4317dcc2fac3ee627b98565830e277730a130fc98258c19363db985b98386a5b730b89050987ffc743229990b9687cb4115a0cad0bc982f9c3fae1fef05df87efc14fe0a4905a482c4c11263aa90574824fc185a2939159c8277c49b23338959cc2c447a7133398b9a836b464713d39874688a043fa217ab05b98382a5273080105c0839cc12e6170b05458246c2e1231f105f14c8e655b21ec30fe18337440b21f310b8482a2c1d16098b05c5825cc16e61f730b798286c13e608ab0b5587c6c1b820de30688825947992085490ecc5cec1176085b04ad82e1c1b0e3050956cc200417c62d990f8d85b042de628e8926cc20042eba0dfd05f18246c1a360b1b0f8d825cc16e61f730b79839cc111608ab0b5582e2c17020b090b8485ac412ca2e599664821526cb33c5913208e98412b60d870bc38c16278b3173b045d8216c12b60b8706c38c166149a16cc902cc273461520b871b40899024f33091b058d825cc3ee6089b05f58e7c25b330be30b6e8346c16e6176a94ccc200417120a1305748c264154a16a5042a832ac2d5609730fb9839cc13160acb05c088ca42e113099840082e24536238b1058485c24170208c10458893a43d5209d105058242c161609730fb985bcc11360b1b0ff58e7c417c53a19840082e241bc20be10bf08332415920ae904e88282c121609730fb98226c163634f105f14efa6111a3069040087ffc55d2178d040f8edc47162287106c682e0417be0b1104fe87f4445d20d429574c7ffc2f1a0bbe9174ce9443fd53ce98bae837f4405134e984b98d4a249d30b891db885b2251d30b8b0b844c3a62e16091b14f882f8a5ed30a130441897044d421f9295b4c25cc4d51336984b9827aa46d3091b0f8d825cc2de6178b05c58f1a252d3080105c4826041c6209310fa4823241c6e17371a244c9a67f6226711e34ca1c42e112c69840087b0415821709194887f4260d3080105c482a0417c217e1066482b24182e3fa11af88282c161609730b79829ac11361feb1610486a61bc60b3d048d825cc11d526a98465820e2755317c305f18f244169922a986c5833cc2d960c389a54c316c14b6083a9c54c2dcc19960c389854ce984139a095b0bc34bca61b160cf30b65820e27653097304654aca62de209629994c27c4161123298b60830e27a53)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9730b888e08a7cc7229105654b98e1bda0e2d04f687bb4497a3263863e829f41ab93c6385518357258c70d2d05388362248c70c0106f68384c12320d190b8c87e142d8a08a31bbe4ee8e1c5a3c2295d1c5e2c109609730fb98232c2ee62ea292d1c2a2c1b1609730679839cc7d4716cb1751c20e46d47080104ac8e084193a393d05c048a8e1bfa0c9c9e51c36f44f052ca38400831841ac20b81138282bcc41470dbd0bde8bc8e2de6372385b5832724e470a130535825ac12e61f7304f582a6c4b023c9d1dd04e48e19320b809491c284c1afa0b7d07214f88e55420ca89711c7e442d913623850582c2c12e616f3044d87fac45053c238bc68a08a584709730bc54d08e159622910fe84e08e14161fd09411c323c18020ded1dc182f54186a0a35071a8383c11de1f9f06af87d7c133a179d06028b6f41cee0ae9156183a342d3e086d17214eb0e7b7a3a609561c5d8441861f4f152185a7c10da09ed05238296c7c862bbc9061c384c7486085b0fed82eec3df609271f2185d4c16c6097506838256c180e0dd5050282b645ef93e4386368b90e74c2095b0683825d27487090704ba4a90e3ffa08910fe88282c161609730b79829ac11361feb103e8390c1a860c3d13c1c5ef419393b83860085e247a060b63124185ca455060aa30ff18c9f4104e085b052d87e6c15f617410bcc8211255073c8304ad8fdf24507207d06a14f20e1bda1747187e8357249070ded1d308256c18760dfb0ba38309c42021fe3040982a8c1aba0cbd17be4f40e1c262bfd1e018e98413da31fd04ad8311c148e0aa306138216c14b6312104938229c61a93c0386f68384c18da1753049382c9c10b6095b067d87f1c2e8e0d5d055189df257fb0ded070982a742ec631fd063685d4c61fa095b05934c7f61c263a6104f68256c188e2261042d8228c124e1752917ec26dc10e20d891b3e8c0841c7538fd85938fdf42ea530fd8613883f618fa08129fbec391c70792f7d8ff887b126efb0b630ba949df61802178906f68384c18da1729042285e6417ba17410bf18396c16c6095b059385d4a6cfb0c0106f6824642e321784993ec5e241bda0cfb062387f1c13da0c130b9482f741089207d8509826cc6b812fbd842d83a1c121927bd867882e02777b0cf306c54aef61706088705638dcf27b7b095b06834b6f62f12092d04ba8241c160e085b06ad85cec1a760d8904c4821c476792abd9b8887bb2657b0e130bb282e142ea60b630ff1492f61c260c13040985f4c3e6617529f9ec362476222c809b9ec380c3de9273d863685d4a767b0bf10be44acf610b60e86999ec2e2419d21f690b644b4f614260d7d05be8310a727b0d99061c4a4f62f120e5b17bc8256c16da08bb1d3085eb42f912a3d854585c22647b0d5b04a3488f614c609f09e1ec36b452e92c3d85748cf72687b09ed165085d4a707b0d6d0f764a0f62f120e13060a828542f921753055d85d6c3e4d2bdd842d8249a67bb08011cee824043e020c1d068e8dd3273bb0a13152e8d57441ba245d05be85df42fda0a1d062189eb413d60beb04b987dcc13160b090b84822c4425920dd840082e2417c217e1060b83804160223051ba685c0c63222b489aaec200417120a1306be8917417c217e1070082c04460a20c91ba64a976100217d5068082204103a091d132a4917610022e71058485c24713a08b1118289eb42e062e4905c082c842e42092110d48218c593a3e9d04b987f2c753a1f789f4ec284c12360be3046989d12753b0a130f658226c14723c9d8bfe87e4a593b0c4305f587dcc54a1389d84008284c56da3bed170e88d544a521f9319168270c62aa08c10b608d4b43d960a6b051c8a4764b820db906218fa042f952e1d840082e24705223c91f4489c24545216c9187c828e415e20b810b9c87b0468f23fed97b4832741886336905354efb614263ce91f7687b4c11723e710f65825cc3e56091b04b28321417c53eed85c48284c46aa396d04b985e2c3d961fcb053585e6c2d920a39064e8970417ca1ea906d485ff419f21f93049e82cca56db29ad1b3688d5472da0973109687bf47759396d8509832ac1236085505f185f947361366d84008284c3da63bad04b98206c12360be3064285d7416462f690f5889eb45c922b491bd6c2484170127ad97e68a652775b0b89050985e2c1136212d0b6487e4c17da1ea91af84a6b610020b89139688f242d920cf10f5482bc461e228ad04b9839cc425a0b8105f687b047af128ad85098246c73120de305f182b4c7771272d850988d544a521f9319168270c425a352d84b9832ac7312085505f2893a2425b0b890bc587f2c14d616c912e082f946e11322d85f18246c1a360b1b04b982dcc3ee6178b05cd85aac6992085497e6c200414261f01044089b341afa0b7d0f898310c13d60beb04b987dcc1436098b058d82c2456520de29366c2004193a2e710535839ac1612097305b982c842de20921048d820ac1c36220111644dd36100229f50bea824d47c9a2995060c828642f4e080f0bc787e3c696a26b519c64f93610020b89050982a0417c217e1060b82124193a2e711af8829ac12d6170904b987dcc2e16091b054d82f8c3f260d4d12ca4ce3610020a130fff8a65410320c19050c8365c151e0d8f0bc78293c696a27b50bf28cc34491a0be3046987e4c791227449246c284c12360d1b11b4825cc16e60ab1044d826ac3f260bfd059a4cc3648220a1304468c83446d2170905f182a2c1d16097305b98226c13561f9306e1826341a69320d85c487cc415620a290b878a0343d8633f49406c284c17c6091b068d825cc16e6089b05cd8374c3f2533f592fa8343c151a0d351c54826aa4beb0dad06168816253eb080105c487ffc4caa0819060c828641b4e17a706cb8203c151e0d8f0bc787e3c149e34b50fc489ad44f6a17e50f728d3a41426088b044d87e4c42ea0be30f8d85bcc1716332894bac30b42e6a365890bac284c11a626751b3ac8aa42e11267585c4820a45f7220750621489d619f60afb042d8296c2e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1317f08256c2fb6093b0fdd8371c184e224b04c4836241be20c6905f887ea43ee21eed06108311c148e085b052d821ec16f60927073d85d4c3f720d39176d87f8c102609dd0bd14bb6e1c260d630b9985b641bf12adb938d87e4a65b70c010bc48336c17b60a3b053d8311c3f8e098906c4827b43dda0c690be487cec11760a5b04ad82f1c7cb61fb9061087dc449020ccd10adc338c3fc53e5b8600820843ee20dad05c84e96e180217890fcd85cec2e8217c906f8826241276095b06038391c1baa09690f764de6e2f120a7b073d8216c14b6173b071d8201c2f922d8b04c44e66e2f121f65154d821e41cf60a5b071d8291c75373c8106c44aa6e2f120d290f948362413da3661049d4926e175a0ccd0ba987ccc3fc5209b843a83a0c1a192f1b8bc4834a466d5271b85fe8350a763717891f9e82624165220cb07098376c4dc20d5b06198bc4262370a5b062d4846e1c2609150b9987ccc2df21eed150dcd28416f5321b86a18250c13fa3c32960dcfcac68370bbd04de832727037080111b482c24485616b113de4bfae2e6a0dad0f7a49fae188e09ec9df5c2e242e2a0de50ff28f3aa7bd70c6304374b7ae142626eb0fc98226c153609730fb98246c12d6264b06f149bae14260d030499832747ad60de29e75c34142d920cb104c2493ae2f4a08029c75c27b43dda0bad1ff0483ae14260a6b044d8b6aa6ed7080105c4838c41a62098499b5c5ca46a960c309eb5cb24414d52d6b85c485aa45b11256b85c5899c42de60a3d0f8d8378a7cd70a1305458262c171609730fb985bcc14d60beb0f8d8eaac1bc5246b86fe826e270d716e705c04a1ae14260a6b044d882aa7f570a13046585b2c12e60cf305358226c2e362daa9ed5c934416112dab9f9587e4a6b570a13046585b2c12e60cf3044d85c6c17c630ab06f149aae100a17d89d55c24cc10c62cf1062148aae142608d304e18992c188524ab87098249c194e3fca9855c2f0c799520ab94e8832727e570be306f187f0c10c60c9c9d95c284c13d6091b05f18378c3d860933051985bf41885292b900887fea62572dcb0509484ae2f122b110be4838545c223b8a9d15c284c3f96089b1ea5488ae11361f929e15c226c5857336904a14d0ae7696089a9215c2e241236236904b9832c452253fcb8b5985d4a5f97173b055d8216c2eb60c470f938f72a47970b7307454f72e557a0e1296e5c27ac12360d43046982f8a539709eb06a14c72e164e21cb939e8e9827d9717890fcd8396c10b6095b0ffd8e984459708a906ea4f32e18c61f929665c35941ba934cb85b9824aa49970c0104d087a841bf130cb8b558215241970c010418830c43d4208210ba04ed2e12e60e2a95a5c20941786086507424f52e3f262d4b84418b8826a970ddb191e827b272970a13042a8b3cc2ef1214b8600826241b120df115004992e147a0c9c9d25c34842fa12a4b999e85f42649709a30fc24892e62423c4b8bd1889825897172b120982dcc1ae62f729425c5e245fc2095b049d8262418d208691dc5c7bb41baa0d470bad8281a7b171f551f454b62e10d20dd49ac5c28943f8a1eae9cc5c37b416ea248b0f6e835727d170ad516008249c2e4e085b06ad828ec14f60c7b06c4834e46e15248b86f6825d4117a0b749845c2e242f1622f3052885b226e173e0b060049c2e2e360be29d85c5e243f360e5b042d8256c14760c47045d836245c2609ec9885c362476223a609f05c208418420bb89b05c284c107208cb056585b2c57e609730fb9833cc2fca0a6b044d82fac2e361f9305f18270c11a625c106214afce11960acb0b65825cc3ee60cf30f6587f2c14d6089b05f585c6c1472177905f18e7c44b812af3840082d844a2522f38f6587f2c46f12cf38441839943f2524f3920982d1271e70b89050982a94113e0bb3042a4bdce1002086104b082e0276e708910ffe895cc19322493061c87e547021257384008becc3fa21f9506a1827ac77660bea9b39c28ec12760b3b042d8256c2eb60b4704938391c1c4e2e629c39c200417120e730bc58fece5c460b8097d9c20041416090b1dd9c25cc3ee60e7305658cb8a7b673ca3061c8d88c1286083914d9c7d7463670e3d064e486ce1bca1f929f59c241c1a0e0b07042d8256c1ab60b4704938391c144e2e629a59c2bc413ca0b449c59c5e2c109609730fb98232c12d63ca3061c49cce2ffa1eb89d99c200417023a2118b1839ca7a67080105c4825141ab20b811d10839cc1ae6097305b98282c15160c0b07048c8ce1aa2082904e84f0ce16060c9c9619c904c67a609730465820e42f063ca30735825ac16e61f7304158272c5d0133d38f6587f2c18560a1b051c824142ef217450b818220c1cc53ed3854d881f25da70a0b0685825cc19e6089b0f55881f410a93cd39fa982e2259a70b8905f98282c195609d1042a838a419213f538714820a410aa2cd107044ed4e1ce617730579825cc3ee616f30465827ac15360b6b061c881f47ca70c9d0fae8350a6ca70e730bb982bcc12e61f730b79827ac15360b6b103e8b04270a71ffb06038281c10b6095b0bad82d1c124e0c2706a38b98a67270a0b1b11825cc13fa28509ac9c20041426171d06be82df4148609eb05f587fac12e61f730b79839cc15960b0b1649ca5041701349385be8290a49270c9906888d08c1871309386f682d6c6c26175b053e831f476271f4706ae4ac4e1712083910f18232c15e2097314894944e14c20b809c89cd04c622529138bc585b2262270a130fa18330c2e892e138b9485f226c271f9b072d8bde410b6095b0fe382c9c497a3a609a09cada416552413859585cac12e60b730465839ac794608389bf1c20042de20af105c08e8841ce608e91cb14b78e1ce6177304b987dcc1516084b19c44878e10723b29061582cac120a0b449d71c9dc411952ae38b78821ba65c70b8106ac820e279c717891dd185f242e761f3b045d82aec10b60a5b04ad85d6c19f60c470fe3827ec2e8e1f2712318b98a6ac70a8b14c88968a72c7097305588a8f262c7) (ReplayFast.packedGroup 6 0x178d12cb827b41baa0c47042d8249c4d9d2ecf9367837526d9f3f8f049349b3e180217891e9b8362413121fb1043885ca418e2384f1c7b836843d422f4e9fa7ced3c1bd92f4f86f68953c2f1a3b4f9d308256c1c0e0d071ea7c35d412ea0ddd04da4953e109a3a6104f68256c188e0a4707038341c2e8e0dc7042d8296c10f60b7b0bfd83a1c114e2fd69c27c384c49020a1504ad8875a7f1f178d042d89faa6f1f0a130fc98bda478552b8f840a85b643df1238f851d826227b1f0cb506ae4b63e142617430fa187b8a731f1f8b05b98302a631f0b730495836127d1f080117b982e04451e393d0b57832bc1939228f84008bdcc17020e99061c4923e1d2a1f6905c48284c2d921ea50fb78287c145e20f705424ac3e714e0c0112fb85e043f620d89051d824ec1676085b04ad85d6c2db6170707438249c180e0e2706ea8cd5c5bee0ded07098214c6eee0d630559832cc122a3bc70409821b4117a17750fc6823443e192df790eb8384a6bef08a30422497de2f1a2e769cfbc25cc16e61f730b79839cc2f160b4b056582c2c55ef333d16138bdcc1ab23592967bc91841bd934f785e287f14185d38f7860085d0469520c08907bc200413320e9913404ddde2f120e1304298a05c11661f3306ea8301c140e095b0bad824ec1a8e0d890b9482bb25cef0c010bc4837b41c262a9b12cb8ec2c1baa174119ab83624131208710b94831c43d4217f11d30827b412b60c470523836ec2e8e0dc70be38216c14b6087b05bd85fec1cf62ab7054e8d01c11660ce2955bc37b41c260d5d11308216478960bd3063c8214c12723757055e8c55a5e6f0a130bb98fbec3ee61f031dfd4ccde2e460a7d06094f4de2f1a3356969bc284c14d6089b0bcd88e241939313785f18378c3f862366971bc246c163609730fb985e2c2d562c36911bc264414da0ca8961bcccf410a93437869f8208c17c60b1b0fb982fac180a2d3c97ebc37b41c26097506ba8d35c1bba09b5049c834e4122a31fa92ebc5b741b0a1f6b0679834aa43af3d270ba94fb5e1c26173b055d8216c2eb60c470f9387bb413da0d6d14f04d35e1bda097506ba837741aba24a10b9e8dd5a5eaf2f690be74dd5e180217f104d087be4162933578709828ec12763841042d8256c1566092710e54c55e1802178906f68384c1b1209890fd8821c42e520c710ba0827b474c217f106238256c10b60c3b06e38309c680e173b05bd85fec10262c170b9e8b79c10a60b1492cbc5e24180e0a0704ad85d6c12760d471d4d4da5e1802309717f08b2ec12b617db049d8bc5c1b1230e70bc088eec3ee130978bc482ca41152310a978bc30041bda0e13072d824ec1b8e0c271a0385d041b121fe3054e87f4c6b8d311784008250c7df60beb05c08bdcc3ee60d591f884c85e3ffa3b731efd8bdca582f0ded140b87f8c153a17a2940bc5e24680e26c704ad836242e523bc693f3c300449021741058a826843d42247a96f3c30041b1209891ce38879c3d421ef890f3c300413420c089773c5e2416da178d0f768311c1c8e085b04ad83a1c12760b0d0fd48262251cf09ad06e94c39e2f120d8905c287f8c3f8e085b0fcd85cec429617c891b3c7e8c7b0e16bf1d5383554137e216694b3c36246d4e098890b3c22fc18020ded0fff8819c1a32171905c7829cc58020d4f06938a49c14b617f704fd85b1240cf32a71c53829cc58020927059387c9c10b6095b0bad828ec15760d8904c48da9c5d4e0dbe90d3c852c10e217c89753ca49c10dd36a78bc48dd1c49013aa784df8f29c654f1fff0496832fa794f08bf06478929a694f0b65117e4929e618e28a69c53c7ffc197d28a785098c49c193a0a6b0735825cc16e609eb070d8250c126635269e93c31b42f1a3a609a93c258c524e3a469c93c84046b1529278be28ee1a624f0a3d049e8250c13d60beb04b987dcc1ce60acb0b7389f1c1b7d2c2784008cc1c5ee61fc50fe887f642fa20cc11c3985c44173127c785128cc1a778f0e1306038391c164e0dd516b082bb26b8f0e71053885e8a738f0c010bc485f2418121fb1041d8c46c2e8126c786f6828ec1676085b0bad82d1c1c4e28069a63c2bcc7df616f3051e8dc8a618f1fff1f238256c4e8e0cbe9ba3c2fc44c8d27478bc68ad1a768f0c3307364ad1e2f123673110348d1e1bda1f9b05ad8216c2eb61fc70fa38c98c1025214786268b2027c8f0c27107e8d01a6c8f1ee5067c4991e3f6217c89d23c284c193a2f870535824cc58552c4785c48219452020a23052282794130a0db10b644be1e193a0e631edc839aa770f0a630f9f8c81a670f0c5104288320a7b0f0a1304e2822941a4a172511838327414d60e6b05b5825cc16e616f30465827ac1c360af304a1824cc1cc6320704f387cbc18de2707074c8bdcc4a012707840082e041ab2330797b9820e2460f0a3d04a1827ac17d609730fb98226c16360dbf05098298c10c60be306378cf24185d320797fd8284a440f0d891d3085ca45fc1340786f685d1c184e280786ae8204c13ba1fe29ffdc5ed42e812ffb93fd8244c51f527fb96bd8fdea77f70a9b0fc94afee142608d30b6987d327bf70e730bb9825cc3ee609eb1f698350a63f7175305d18e2427df70e730bb9825cc3ee609eb054d8e3ea65f70dab05d5825cc3ee6089b05f58e3ee40fa0942947dc32745bd62c2b05354fdee14261f931895825cc14d6286b064e82f8c43222d8096bdc226c153609730fb9827ac1236096b1e788350a5cf73f011d88826224cf70c25051287bda54f709730fb9829ac11360beb1a3dcbeec1285247b86f68384c11fa0afd0f7c481ee193a0d0304a14beee14261f03058187e4c5b020c9c99ddc2d64193923bb8bc48e2ec2f92173b055d8216c2eb60c470f93827b475761eec9b5dc7bb45f7a0c469d5dc926c1c252abb86d687ad42d9922bb86f68dcec1c252cbb8bc487f1c767620109c5dc30041cb6093b04c4836241be229809b9dc2b0c2d861fe29d9dc5e24184e0e2704ad85d6c1c8e0b3b0f76831a41311293b860085e241bda)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda506ea54a8616121709040082e24196216b11ac4532862eb60ababa50cbcdc3dfa3dfab250cf7ec17fa0a130bb98d94c7df61f7306818efeac1430bfd34c087e4afe430a1305f685d74190609330f7155c86f6421ea6b390d16041b114721845299802f64332af101f56c8612e6089b103e52c8675fe3eb33c008fc02c6430a0b048582c2c12e61f730b79829ac15961feb1ed951486e982212abc90c27b4b2434f010f765a48614260e3d0681828f4107208cb0b65825cc19e6089b0b8d87e4ccc4308d30f715188617520854bd10c22642f4a0c391f5783a12e4430801041c830e41ab23922be10c2c943e4a0c2eb610c3274cf820d4304a185ff488430b890509832741a060e3d041c8232c159609730fb98226c2d561f93055285a9410a967c18400827ac17d609730fb9839cc15960839061c85d6472457dc185c692004d3816dc185658e4f454a175c186fe82a64482165c18f76835b416da59c1b1a085f22d383318138808311c12b6085b06138249c102666c1060953b0612b60e4705938f72acd830ded07098328c3e466ac186ae8358c2ea572c185c4829ac12d609730fb9832ac109628711b325d306d1820dd53260c5e241c260ce504548d0f2d1830e130ffd8281c10b6175b04938351c2ea60c6d04f653d06109616c8bba0c5d342e1223cb0fd551d0614d60b6b04b985bcc141608cb057993602c68331cb070950d0617123ca30bb0829ac12d60d6b05b5825cc3ee60cf30b7982a2c1956086b0425828ac15e608550b64820043ffe0af1195f83824a88224f306ac8aafc2f994a418bc4822344b2e3caf04c4836242e523a6104ad830ec181154418f8282412c883178b0425825cc3ee608cb0bb9825ac80815041978d8fcf2c08327e704c4501066b7e7f81841c8ceecdf030801041c8e4f46dfd57818bc594a0412e609fd14e556e061c2608bb055d8256c2eb622610f938ccbafb03658106c457606119e0a0505e753606667a29debac0c7b3c140a0b4eb2c0c869c2f1145818bc48e2ec18e217c8b4c0c2c2c672616f3068187fac1285418184008cc1c5ee63a4b046c53a06102a3faf06ea8262476220c06bd40dc40412b6093b061396402e5030b8d17e554a062f16084b04b987dcc13d6096b103d5320610020b89044a87f942d920de105f082f42d1030ae9070452206a802178d149e5420610461ee2b040c24ec1a0e5500bf80c216c3f8d5f0185428337413094f018bc48cffc1c25570186f69500416b623470bad85d8c76254b0186f68b6fc86023d8f05ba50c061802248b16df82ad41aea75018fda85d02aa03540106c48262418e2291eac80c362418e223baa480cb6fc182571018bc48384c11760e4705938e9843dda0bad0bd68f7faac0354013300c5e246ce63eb32c00836241312095b045d8391c74c21eed0b94831a42f914c0186ae85ad42e81540186008238415c21740bc00c256cb003174706138befa90031789070982d1c2e8e085b04ad8311c11760b271d3087bb467ff086d0fd68f7fe4cc217c896ffc2a641bfa16dc92ffcb6fc1ae939ff86ae85ad47ff531ff85ac87b64193a0e2306c24dbfe1ab20b80937fc21b463f93aff86008c24c65ff1f6118bf48bfe10020e730ba58226c1702207d0f5885c246cea0e8b04c58362c6ac60b730fb9833cc3f560aeb060d82fac2d9608390f58885fa62ff0ce10ba0485fe10020a01074c8e4f413820c99046c838f41886094315fd8348c100608f50fa64a1fe1d320999103fc2e047f7f1759064e4befe1bda2dbf1f238304c1aea0b750b5e87f741ab92dbf9931837b26b7f0801063083584170129bf86f68384c2ec60b6306ae85c8c2ea526bf871f8eafe179a0d76955fc7ac4170132bf85748f6aa457f1fbd05ff4f2fe3f7a0dbe965fc7ef419bd34bf8bc48b2ec5fc2095b072d85f6c127617c706c4826244776243f060085e241c263697161f8852c17e20c690fb887bb410420a47052d82fec787e08530fe98b3dc19c53c3f949d82b92587f17891f6b85f22487f0dd514258a4aa507f0c510be84c0fe41220bea901fc275c73bd3fdf8bc483134428e3f3d173d8256c1cb6093b10658ec6c3db6284b10084e77e3d7e2ede94efc2004660e2f7306ac8b24a5dbf178d17f08256c1cb60c3b049d8381c1a0e17470be3836241312291f1e0f830041bda246f0fa0829c41442358b1245825d41aba0db506f782d74100a2c5f1a2f82ecc13fe094f044b8337c1afe1eaf1a57881f244bf0e8d051f4f17e1d1a16de962fc3a343dbd345f9e8f8367c3e7e0abf04478fa7c6d4e173b1f6b8216c7f5e1ffb0623837543dda16e5141e825b43ea62f5704a18cda45a6d3e9f840085e244f5e0c690fd48a12c635e085b0b8383a1c2eea0b0d04818250c7df609eb04b9829ac11d60c9d04378e1ac14c61f59059e4f47e13fe094f044b8337c1afe2eee948fc30042f120e711c5d85d042f920da10b9d825d410b608cd13f54f07e1802178917e585f2452ce0c690434837c450961eed0ba08311c148e082105108a24410b60a5b1cc5825d411c6088706fa8d144101a24aa9777c30041bda0a3f123785e043e8208210610829c414421eaf12458e62c1aba0b5d14b78da9c7dae379b1fd7831e4105e16cf044887ff4113227230bd28a47252df17890bb78302411c63117190b831a410d2284b048185b3c635e08e5042d892aa48df0c0106f685d041b423d4e9037c2f142edd3faf8bc482fc4102a27c893d7c30042f1217c90b9d87cec10b60a5b05ed820ec3ee2178106044c6be3f0e0c471d574fabe69960cca9757c385416da0dd51d57c2bb4768e0e129957c5e243d92292e9e57cc25c66ae0dd49a57c226c153609730fb98232c2ee6096b11974bcbe11320c389b97c38dc3f2e376b1a158ae02665f08a30ba948cbe451e330717b985d6418720999064e4a4be2f120e13181782ca411520ce506c4828ec1276085b04ad8249c1c8e17530fff832fc1ada0aec9817cac3c714e17891ae785ca41b120a3b049d8216c12b6092706038bb3a6b9f) (ReplayFast.packedGroup 6 0xbeb04a1834cc10aa0ba50714821e4192216c9053d839ec12f61f4105548216c14b6095b0fcd82dec2ff60e3b2a009810413f15189840082e2414260bf30465832ac13d6513105b585bcc15e669310bde9d1441c860d33042a82e941c5208790648829ec1982085b05ec82dec18b21ef8bc44c359410f20a7b073d8216c14b61f9b0b9d838eca8026010b784c30041bda0a1334f897fc480121fd10be89b7441c2270093e0487e4c1c66178d28848246416320b0f04db82fdc13ee0df7045283594140a7109a478884aaa2137e093084c25dc821308a528b05f82690025ee116df8256cd7220c2738f085edc176e0db70f92828141aca0c13109582a8c4dfd7c09844d8326c1536097305b987dcc1a9608cb0fa585dcc12d63ca326305c026141e0c770452960c280130a0b2d9098c82bfe363f1103e8226c1536099b04b987dcc2de60a0b0bb98312c3fa26fd10be858fc6c6421fd10be89d7c4794675c136105d7c612d60b6b0fb985bcc10960af337e85a7c618020ded0582903c412320d19058c8283c161e084d0bc48284cbc62207d0fc998c841c661fd10be8967445f960e112f5885e441bee09f70502923c42f920b6d070a87bb454360af8a478c21b4c98209ed1f7082ee281e30c0106f68284cb4620c7704bb82134b82248012f708b6fc12b66b910bed836ec1a0e0dc70613978c440fa1f93319087f442fa259d117e59e0441c22179105db97ac41b6e0a0520d88295416aa0b250fdb837949f627fb1066582b2c16e61f730bf982bac2d560beb042a8350c12861fa50b7e8200c12060c9105ae87d041aba08590ba08336418f2286106fc5fec653be083905ac8ed4a9f630c0105c485e242f7a3ca33a28829ac12d609730fb982fcc195609eb0425821541c861fa50481832442d921f41055485d042f920aa10436837e4543609eca0d8c304c3d867ab0af58c5e94e6a21711044c825cc71660cab27c85eac614260db7050293cc412e60e7305358f28c465e0ccb056582dcc3ee617f30b5582fac12860d3322108215416ba0ba50fd28f12c42560c910fd6914c29e630a1305f98232c195609eb289882dac2de60af3349885ef4bea20e43069982154174a1fa510958324410da45318fa0827b42ee23e22b498c200410720d211147544c67946232f04a18340c76a55e31844d82a6c12e61f73046585dcc12d63ca31197568c6114a7bd1103e8226c1536099b04b987dcc2de60a0b0bb98312c3fa217d137e89cb84b06317890709826941b4a1eef0ba782134cfa24dd106ea5bf4610020b890b88834447f6567d1850296744139d7bd1b97087bbc109a5ed10ba793744b5420a0504e798c84dba359d10be8537463ff60c072ae8c216c12b61f9b2a009de42b3a30b891e2082144a5a23ca315d1907464e0a34410b6457b46171217a53190822643fa217d139a88e2cc2e2209730b64832ac8c4152d1840082e2412d60b6b0fb985bcc10960af30b648d104170144d186888eccaf1a30a6b04b582dac12e61f730b7982a2c10960af3295057d46f32274512e289ed441c5a1fff059687ddaf6a31fff23289f54418be3ca2b9a8c7f442fa2171106888e1cafaa30a733f288f28adaa31789045d8391c13da1eed043685f2459760c690609826242f460e3b052d8271afca3090f06778257c2ebe0a9f053b9c784d72146518fff87fa4101e0d8f0fc78293c1a1e1eb705399c78497215c51a6289b1463f7a094ea628cb2fc794574518509829ac12d609730fb98282c19560ceb042582a6c3fa208030fc985c442f4a4f91a64082152ef230d072c0055e461b5a173504f682dd47b7a0e46b5c8c21349b214b918fff8203c1b1e1f8f05278343c109a0a7326c8d2004bdc25c1104ad8341ccfc17991840095a4412020d010b58972441c120b89074c98c84716617d11a2089b52ad230d9f304859a461b5a173505665ea461c2608730bd985d4a952317f5214887c1c57ba2c00a148c27b4474217f4ae48c284c15160e8b04c5825cc16e61f730bc5830ac1136092b057585aacdc216091840096c4410320c19070c82f6419960b73049582bac49d60e84ad88c2004aa220b8105c48f28cc642661104b585f4419621f730fc893d02aa230a13073985dcc11e609730fb9833cc1c560cab06758212c15360a2b3708c200c3f2617a51df582152cc2308011e5198c8414d60b6b0be8825cc2de60a8b05798deb41c115c11872d8bde412b608bb059393c0474c1441186928a59af0230c010b9a839d42f6a3d611e1e54046802267e0b008c5c94fb01401186f6836b42e6a248b06ae8293413ba0accb3f0c30041bda0b7506ba87cd4116a750106ae54f862f120e5b17bc8256c16da08bb2d708f49c2f9155e18bc4950041cb62f7904ad835b416da6ae0b8f0d5004109a0e5b04ad97b82fdc317631e3157b8611760e4705939648474c156e196508a6facdc30c4d28208ff7af5c332ff060056b8671fa0e12b570c22ecb3814ae1b1a08bf82e5c34fa10bc695802c5c30b890f5982ecc172a17950fca881f411360c9b054d8266c12e60b730fb985bcc14160a8b06a58232c13d61f4b0bb9825ac1896486105ea8239c2eae08d70487833bc2f3e095f0baf8337c1c5a6161273085f443fa21f110b6487aa416120a7724b0c5e34e2c30be928b0cc24cac0161618bd085d8414ee0be90bc691c829cc30b890f9282c94114a0e2f06d7829dc2e120b09065889b22a4c3080105c485f443fa20b110f888feca98c353a1061c5d1866b7e6861041c59186164a08a5073390104134d6861bcd0830e290c3506104eb8bdcaa0c30839061c9ba8413ae36a329d05be86189a4b20a7d0c7e6c1cb60b5b042d8256c2eb60c470fe382c9c3e8e75a0a9d0c20043fa229df11979060419820bed05cc5d6862f1a2e62aad0cbdcccb43083928d0830e2f3430801058485c24164216c105c05468610027ea11d2582e02fd430801066087f42dd431ffd054c8c6cc148556a18f5483542cd433491054551a86589209eabd50c28b4ce415aa18bc48384c134a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6398abfcc5e442f12639905e2836541ade1fd11080820541c22095b30a4822ec3ef60c8734a4827e417ea0a05043682b3c2f920aa922685c7e63d7a579131cc836543fa217d123a483844dbb20acf0fe782814f1117af9850582c2c12e616f30bc5829ac11361feb199e881f4bcd23ca315c887f3ce9720acf050282f143f8a6f7906b782abc11c20d653c448aa6c9d016f79860082f143f8a0d6f0557820541aca788906ea83a4440421ffaa9bcc30041712178906f69ace417aa0c35051a838d412ba1f6706738335c11de1f9f06af87d7c2d3e0e7705f482294bdc2442904ad824ec1a0e0975073a85e843d7a639906ca82e543e2a0bc50fe282ebc125e56b906e79b6e414160b0b04b985bcc2f16094b0ff58250c12062fcb39dc834341c1a17910fa8825b42f921fc9043885b241d1208f10bd45cee61d0e0987042d8296c188e0d271ee55b6e63fa217d1070885e4441c246b938dc824e41aca0a0510955c6e610f60c7b042d8356c3e0e0c47065d85c9cb24209f4ab5ccae44dbb217d0a35cc2054a9720a0b0585825cc2de60a6b0ff58250c120609f9050287d3ce9737749352c552e614261fd10be88384441c24f39050287d3ce6a26e493af8825cc13d6635906a153ce6425609f906b28240c3e9e094319b49cd42d6737a39066a82fa416ee0877074b829dc136e08f7057b87a9c134e26410b9d822ec1576085b04ad85d6c3f8e17473bc88f91c3e4e2dbf0bd08304cc73229bf05e287edaf4730c0106f690864f2b20d19058c85c64174e1fa706078243c1d1e084f072783104161e09b72f70910a4114a095b0b7d837ecc5b2639906ca82e54178a1fc50bfb82fdc93b217d10bc89b7641bee0815057c9e764158a175505f88f38adbb30b891e2082144a5a23ca31e9090742f3b30815057c9cb64158949d9850582c2c12e616f305358226c3fd63ca304a18d88412060df7040a8bf2c2df20ac52eac9cb662eaa1f091b3e58b662f120a1317b9825841ce617730579825cc3ee616f305f98282c13d6084b054d82dac667a207d1e518ac847bf63efb06fb8240c5f9643590bc887d4417a217c90fe483244c6b377491e4e50d663df20e5505fc575662f120bc50fe285fdc17ee0bf11a5385f22f2b3645904f082d9c11ce0ae705f38385c2e2e09a704529d9642f4253e8bb2cd8e64178a1fc507338299c9d824258b52cc284c1416362304b985ff44455425986f685d1c184e3e4716df85d8c78c60c12b22cd84241bda5ee124008256c5b7e0c2735c89f9442f4271e105bb821dc11ee0af70f5398e64138a0bc50fe28f91c18261fb73f7085edac73368990fca8ccf42f161f8b04258312c7166097305b987dcc2de608cb04f587bac2ee6096b04cd8f28c5746330706a18250c3eba2fbb071e94a0419055a998bc48384c155a16ad0bf3820dc131e085f063f825fc1bbe177704268229411da0c472ae88391ad1330c010bc4837b4a4320955066a85b541bd20be90f74839dc1d2e0c77067b85bdc136e09770f538269c2f92084d0b9d87cec11760abb042d8296c12b6175b048387f1c107617bb0bbd8396c2e8e77911f2387c9c5b7e0c1314df97fc480126dd106db87f442fa20bb7070885e449b515219a10c85b9ca0314219860085e241a820b41059885cc413920b37065b85b5c1d2e084d04528d9cc1d115019860085e24d9d20e4104a087f8410220c11050882f2415ce09170f8b8269c109a08a531f454fa69d827790b1f4d7fc480126dd104338319c140a79e9050187eb411ca31e0bcf4c37b4b5c2095b0ba38309c7c8e2dbf060996ba41aba1fdd041e8300c3f720df506bd85d6c150d5ae986f68384c1ac60abd05da85d4c1a1a0d27052d8261ad9d30c010bc4837b4c6d20a35071a82bbc16be08df0b4f839dc109a08a52ff890024dba21f4f0fe885f441b9e0e110bc88281441c2212b1f6b85f2416da36bab1b4c37b41c265e69072e8254c187e16f70426995a6114a22bb0fe38309c10b6095b0fcd8391ca80209ed04368b2eabcd358c90fa9971a4141e0d1f0f77831dc109a08a526e896a84c4d25ff10ba7589a6140a09cf3e34d0024dba15c698600837b4ee520cf704db825dc109a44292e0892004bdc22dbf04ad97fc480126dd135c8830ec3f760d0706e38309c1b6e1fd10be882edc1c22179105028bf2cf0225aa9052a82c949b5349a90ba085a8415420e7506fc87cd41d060d5ca4d4c30041bda1781045a820241cea0bb506ae85b6418060df905068203452620df4ad54c5e241bda3e470609902a42fba1fdd2148839d410da17b5109585f2418aa0b6d0f768311c10b609bb0493835a4537e0808a054c37b41aba3c4b06b182c14fc117729845285e34bc516729840097fc480126dd10fe885f44f8120e51062894b447946692905818beec193a3b5305f582e043ee60acb1c9e5a4a6100209431f7d82fac17021f73066089ee2bc530c0106f6980a412320d19058c8313c161e5ff120049b74413ee1fd10be8837dc1c2217910502910a415f20c55048a9c42288530b7b0bbd8216c14b60c470f9d8349cf241602986f68384ca2c21f7d047e833f415fa0b9d052987f7cab92540104708316c14b65ff120049b7442f76177b056785f44ad921fceaae4c3004f5921781045a92724bfe20acea4e4c3a441bea1f0720049b74410b617d10fe782eec16f656c98bc882814571e09f8bd64d00243fa217d1070885e44bfe20acf36e887f3c140a399b3c448cb6c10b60b7b1d2d8315413f158c986f68384cde120c5d0fbe823f415fa0b530529833dc114a7a48bba4c250c1a860d03115151d263fa217d1070885e44fa9208b530a482dd47b7a6d50bea4c3004d29244d105548ec2c2e8217b506ba83434567a0906b4a4c30041c42174117738ec2ac2932c63045a838ec46c20df4b724c2a6c13361f730b7985dcc18966fd0bd24c2e2414265ff1200482b3c3fa217d136e8838442f221fcf3e048281440fa1f933c4482abca3120973073985e2c14d63ca334988332c15960b730fb985fcc2d56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x228ebd5ac39cc15e609730b798232c13d60b6b1f29830e2f96b2f730430839cc41ee0973071583a12c96b5ed53f6a512d6195616ab04b987dcc1ce6098b05659d182c16b0a130b5f904d42e861f4305498345c2e6e0e7f0ff68344ceb8a480116df82ffc17660a250f718246c1a360b1b04b982dcc3ee60e730bc582bac12160beb06a18200c667a2f7339a8504d62dce09d7050992f541afa0b7d043f85fb4143a0a432e0893714eb8a480104f5837ac17d61feb04ad8b6fc12e60b730fb985bcc1a0e0d870bc3827fc1ce6178b0ba582d2c13160acb058594044144a0d3f2dea9b4948fab287105e69d182b7ab333d157b9060297ab08bf3ae2920045b7e55d536ea82894bda96dd5af6a93756184a61e50f7b55756f3aa69d5061296b52f3ab7ed52d6a5675617167460b4eac20bcb5aa0a050bb082ba4bfe216cebf6ac5d84e3295ed595c88f484ed8a59d1152555b5612e60e73126851b5614d6089b17dd56b562f126d9517b98218412c252c50739835cc2ee60af304b982dcc3ee616f305f98282c11960cab0675827ac12360c0b0f758212c15360b6b199e881f47946094306a18240c5f765b0529ca87bdc16fe0d4f06ff8327c2ffe0a3f041785b3cc3ca4dc53ae297044140a095b049d87eec1a0e1747282a82b5414aa0d250b92910a45f9673b90bb787abce8aa0bd1064887f242f920b6d0fa885c341bf20bb50bda85b62e8ab0b890bc8835441bf20ba9062c8a4044d561f5d04015415618027b2104c4835543eaa2c0104938349c10b60a5b053d85dec49961741045a83a44e1495395850982894fe4234c733108200adb2b51952cca87ef4e32a084f048f85bfcbe29599586a78327c2ffe5f14b8cac2eccbd295195847b87bdc17661fbd2f4ac289480125015199e87f442fa26729214a827ac17d609730fb9839cc15967094a14ac250c1a8669211da99c254119616cb04b9833cc14d616eb0b8d9fc84193970958400894044f8e0cc1069082e02be2b71153df28377c147e17df05d987ef4144a501520048ccf4ce525ff136d2976042f5e0d253d908b004124e0b270f938216c12b6175b051d82aec52cd711586f68384c12fa08fd057e8354c1bfe1fcf05d987ef4144a4009280a8ccf42fa267292ff885e44db4a0acf06b7828141a4a081504fc82dec2ef61f7b042d8296c12b60a3b0f9d8a59aa02b178b04258312c12e61f730b798232c13d6177304b58266c93c97be5bb7285e2c10960c4b04b987dcc2de608cb04f585dcc12d6099b30f29e7943f7a09ff1e515e796142649e506be8d24a93cb207d04a19bb941a8561e5851282dfcf1ca095b26e25bb96716629b319835db96667a5f25233282dfc105e4dc52e089d71412b61ebd0fad824ec3f760d070ba39e394bfe240093e04881f4d1c978e584e28e49c40dd68e5860087f442fa20e110bc8975942d9e0a053eb28271415aa0a550692910a42ede73a50ba087d04512231170b6c8240c1bf17d65bcb282622bacb735137249d7c4dfa209731efd827acb609796585029ec841aaa1f5516008249c1a4e1727042d8296c1ab60a7b0bbd831ec46a270a4a332c5e241c260bb30fde82894c7e26729200487f442fa20e110bc89b694df4a0aad0b5687ab414de0ced06928291c1c8e0a5b04ad8221c490208b504fa5be969b8a5c113ae28256c12760dbb068385d1cbd4a0d2504375ce961c4217b53494825d4120624cb18685b696ff624741046582b2c2d9609730fb9833cc2dd60beb0b8d8250c1a867f21349083272bd4b0989066795a94140a17ceab52dec841aaa1f5516008249c1a4e17270f938216c14b60d5b0bad829ec2ef60c7b055d98044e14a08b511a887cd41a72085905dc5c2961bda248b1cc58357417ba0c78af92c287413fe0bb30fde82894524609eb05f587fac12e61f730b79839cc2e960acb05859360483016d25be12825f41c2e0d3704278247c1abe087f0b7f823dc13fe17df05d98213452465c1104f587faca80209730b7994b14eb8a178b058587af4667a17d10428828946b257c25a7e287bdc15be0b7f064b85adc1a9e0dff064f85ffc147e084d2e0895004eb8a76c50f5e8f484667a56b8a7e2d2b148d8a333d3b629af128f8b0e4705938b0047b956bc585c485f44788208510b6494b446882341b13825b7163daa3d8aa6e2c2c9c9d8975c5b5c8970445802092705938216c12b609070ba399f82a38b097504838341c10b6095b049393b1658025ee0bb62cbdcc15e620a3159051b1614162b9104b9829ac68354ac58425973147a4152c584ff82ecc52465e8504f55731679a2341ab662c5e241c260a732d4c96114194a09a506d28359c2ece0b570507833bc15de1fef048f8347c2e3e1f1f0f77831dc109a0be90452937441baa514517b9839cc2ee60af304b987dcc2de609eb054d82dac40fa3ca31b108350c139e5b05252254516c7320d9505ca9c91414160b0b04b985bcc14d61feb1e518ae44e97209cf2522c28142e9d72458fe885f44dbb209cf050285d3ce6a275f13724825cc794609eb2d828350ab08b0ded27c2829741cba1f17065b830fc2dee084d05f4995a29f0b178d06f68384ca6f2085d062e825f43efa08fd067e82bf4142e0917059b8387c12be1fbf0f7f83a74173a0c53052987f7c19ee0be904529f0142f424e85050597a1612e60e7317b953a162f122f730430825841ce60d730bb982bcc12e60b730fb985bcc17961f2b0655827ac1816084b04e582a6c16d6333d103e8f28c4e0a3dfb1f7d87f3c1c722fbb17738ec2cd60a5b0505678281473362011196d56c16c6b20a12b582c3004160a690505e883844c29217410ba885ed41a1a0e8704c38216c14b60a3b0f9d98042d20b0b89050982b441aa21f8905d49581410aa1ed30fc99dd2412c95605854a82f141bb20d6f0b5c88404102a0acf04ad828141aca2ee0be02c5e24f5f248052a009d0163f360e5b042d8256c188e08bb10a05a0165c821eeca402d0014155e77f90fe2979a2800b71f93bfc85f44aff256b90fe75dfe61b2a) (ReplayFast.packedGroup 6 0x1ea917da52e7610020b8905099fc7415160e8b04c58362c12e60b730fb9833cc1ce6080b0ba5829ac2dd617f305a582bac121616ab0b6590104187208393f0e9327414020cc11c9e8326411b209d1071e8354418860ba9040187b4c10a94c9d84008284c919a0b8105cc85d641a421f5d04e88310c19220c8306998f34afe3b08010b8482c24aa3a0e7306b985dcc12e60b730fb98352c11961f4b0425830e41072661d0b6082c846fc649cd2a165547610027461046582b2c12e61f730bc58242ccc3a581d0f589d5b2fc3b080105c482c8417020cc12b5082742cc3b080105c485c241612601d04b9839cc8f6a0ccb056582dcc3ee61f0b0485960742d9217b10f548230413a1581d840082e24105208b11bd682742c03b080105c48282c2e1608cb23da830e410720d730b6082c8416e617b1060587e24646553ed840082e24f1a24b6d28f685c2416120cb10b589d33417023a21073987aa4135209731669547b615160d8b04b9833cc1ce616cb119753bb617120a130b8a827941bca7f6d0b6456bb61426526130508d88ae5db080105c48282c15161fd10be885c24161208290460824843d523a20bc76c2a2c131609730fb985e2c12165260b076c2a8c11466ac0bfb6ca39c3f255f6d864682544572217d0bbb6c30041bda0c35051a825d2f6db56e13ce656db616ea616d06ba52db611320c391b3a8e2cc119616b104b9923341ce652a0bab6dd3341701556d853582b2cff01456db4b687edc124a17b6b4b6c34942e4a0c2eb8b6c5ebc1a4a0976b0b6c30041bda0bb51cff579b610720c3906ac82d6441ed566d8600837b49f9a2dbf05da85ed498020b74b936c29ac12d609730fb982a2c1196084b23da531b6189a3afeba36c27ac17d609730fb9829ac15962ea2b436c396c12b64ae117f0824547d95406d84f582facbf5b09730fb9839cc14d60acb33d6cd6fc5d4547adb8808256c1cb66080b5d6c7b94a7594bad858499a843e8953ad852c8e44ac75b6011065750eb613d60beb04b987dcc1ce6442cbad6c232c2d960973067985c6c17c60de305318318c50d551ad8b658feac19e60bc3138557ab6fb9a5bccb756dea441ba94ead8bc48384cf5220dd50fb2823942f9217530fb68260c1ad216b306fc8932c198a2edab656c32c42e114cad9c758384ae95b1789049387c9c10b6175b062382aec3dda414d04f6542b6184a0d76b056c5bcc16063722bf96dd0142f115f2d915d85ffade5b0b890739835cc12e60b730b858232c19160839061c8e08414b2095904f8883dc3f1217b0b696c200414d60b6b04b985bcc11960af31e28564b6db821f7305f582a6c73e20be3048d85c6c12e60cf305358fa8aec5b462d05798b9245e45462d873982bcc12e616f304f58246c16d60de305f188aac2eba2708b616d1a8414854c2d85b187b12e85b17651afb550b617320bed046c510b62f16098b056591ed2d05b1f95103e8226c153609730fb982a2c119617733a3053f361c5a25febbe6cb6fccfc157cd873e839d2cf9b1eb111b49f73497995bcd9ab18ae8c78d14bcd85f185f0c1b860c9d16f58c9a2fb9b0a6b04b5825cc3ee60a8b04258f1a2cb9b16b1074c8d9d2f39b178904f68bf2cd00949cd840082e24919a1709058482ac46fc674cd117f82e04744209730579826a411960cab04f585bcc10aa0c3905b5832e414ca0a9922108310ae99b080105c482c8419e208390b648b08c119548cd840082a2c1b1609730679839cc14d616cb05c0830e410720a991fdf51d361426454d3c6882f8c7e560bc30fc9883ac1536099b04b987dcc2de60a8b0bb98312ca541454d848d87c6c485609730b7985da41ce60b8b1c0d505362f5a3940bf26c323c173e09d720269d93658be564da6e28256c12765f0d3008910442e5e086f27c68d6ac849b2f73335a5f1363ffe09d71d5f8323c173e0dd70f73832fc2d7e08bf04df82fbc17d2404d2a0091632809b0e5b04ad82c9c580253e0a7c6c39cc2ee60af304b987dcc2de608cb07158246c15360b6b05099420414c63deb064e87e4c13322b4b072289aaa8b1b0a13074687b7c8f8a75c52e088256c12760d070ba397c3488226011043785cbcbc626c8d0f688bdcc1ce6177304b987dcc1c560cab048d8212cbfe96c8dbc4699ad4119609730bc58ccf4ae19788d873982bcc12e616f3046582dac1872083904cc8ceeabe1b0abb17e585d6c3e4e2c00ab86cbdcc95ea17cf34fa9e434a61a0d250b9299432a61b0d8904c49ec8458021f270bad82aec6d4e65813286c21bccd6a172ebc86c30041bda08cb066582b2c2d96097305b987dcc19e6089b049585aac17d6171b3bfa8333ce01a50553d908240c2e7a1f5516008310c1aba09270b7e8377417ba085b04ba829ec2f6a0c79074885d02e01b0a13069285c9410de172f2ffad42047bd62c470fc95dfd6c7ea0d250b92821bc2e5e08233d1085e94a1020a45042a58fd61b127b210f988b0043e4e175b055d996042e5e08230bd2822641b0969f58f6a82354140a728106c482624199e36a732c087cc410de172f39108208c2f4a089918c78332a95eb0a13053c901d4d2ea08cb066582b2c12e60b730fb987b2c3f960b2b05358226c2ed60b9b0b5594dd43daa08d5394083624131236a732c0823c410de172f0f7282964118a29011ef587e4aa6eb0a132a3a979d4199e0c43044185c0c4b821f9314358b7fc14ca094d06e95a5d6660e38211147829642e5e086f049288402bceb0a132bda8232c159609730fb987b2c3f96089b0b55951d4199e0dfd0bfe832743f2609590bf28e8ac11720854aa3ac2ce41472707504378349449026dc53d905c1d63dca0a591ca58c22a80eb09eb05f5825cc3ee60a6b056595ed66d463306b3dac363417bd47b594389d182f76b5c113d7056ed6bdaa7194b5dac5e241c2608bb072389904155a16ad0476576d6bdaa5ad4b6dac34942e4a09af05178208c936a0a6305ac8b12c2e8949b5be5a9ead4cd6a08cb0665825cc16e60a6b04958327413320e84b35ac20e41ab2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6963843687d941951716386c4826243e6208f13d9096e8c167243c337919298cd4c6086f2de1946b45e5d6a63bad69c88294c70a1305c1828fce50279cd220898044128e176f0f578356ce4425e310bd28226411f608cb066582b2c1c0a097305b987dcc14f21ecb0be585aac1c7247a3842a89ccc43655ba386f690f0cde467ea305f682d74f6460d5d0f7e9d48cc44673c30bb791eb449160a590f7285cfc126a21e306118266410ca25d6bf51daa8c49024411073885cec10b60c472d519e734147d5aa3bf26838fad5470a1306df9828ceb0275ad041c9fe0416b20a6b07359208c12e60b730489827ac12361eeb064182f8c11a60c42b051cd82c14b247ad3f2687ebade470bb3103e828fcbe1a5e312391d80443d5d7b2386f69208c16ba0d5d3a919348c1766207d39e19748e15361f7336e05348eac464522ba91c300449020a2112455148e14261f93044d8326c1536097305b987dcc119609eb0f759a08c18866dc106415588eb84609730f6587f2c1472622339e185dbc14b22d4ab111d64b4eb0275ad37c05708e142608cb04f58246cd0460c430441824cc1bc673c2b411c7d7418714823864e829ac12d609730fb9833ac13d60a9b0401881f47fda0c4339e190f0c5bd55bc3908091044be1a0d2eb9e1c20bc2d9e0a053d9050f0e144a78e4bee1c246c1a360b1b04b982dcc3ee60e730bc582bac12160beb29309cd4410060d42b0e1c20041426530304e29bd0c2e861f4307498264c2e6e0af7060282ba42ec2477d04f182ffc164a1f2505b785abccb9a58c3335a82e042d963bbd2bae5630e1ce6177316f1825cc3ee60af105458212cd95a3240b7a1c20148c86088d2b2e8256c1cb60d070ba3835dc157e09d70574832341d1a17610f9f9850c181e08ef0b77912d48ffa1f2516df828bcd72249fd3c08827bac28743ad34169a974a7da762d21ae8b0f4657e551d0b845190e14266c4306be82df41c6e08f7052198c0c15d209eb16249b00ad887080105c48284cb70616a50f528395c10ee0ae923c191ff4164a1f2504d7828bc2ec2788d32e682e042de20d59127951e0e195656d52c0156e0e13ae518305bb9b60c1766207d0f7b978c43e4a17b6b6c1de60c8b061ef717b9992849f094583bb168bdcaf3075bb50f7b94054667a4503280c5460e15d26083294185d843e7e72ed2281825cc1ce60a6b044d9b00c6c4271952d2e52a0ed722480116df54a0e1766176104009d40c1afe0b250f92831bc3e5e788d32e699ad4170216cb0b78833cc1b1632beb041c5d849e060bb33a819ec0c1afd4f038f9f9cbb412e60e7336019e00af6070b250f92831bc3e5e65cd35fe54c0e2f1a63fcb181c284c1afa0b7d047b83014d85a24d0ba81c81f4791272ecb281c2134161d4503850999284dc0609730505827aca4c20d43062595e0417fa3df0b701c5e2c11365aecbb01c2bcc7df674a130565180e667a178b04258312c12e61f730b79827ac12d6099b1a3d5700e1ad217c8b601c2fac3fd61f730b798262c16166ffcbc01d1b5412855803865585aac3d5609730fb9833cc1ce6098b06859bff6161245fd0b845dff6896a47fd341699ca28ffb0b89050985a9471e56bfd84009e2345f66283f05c058ff6191e0def0f9f907f2bbfb17470613924029bfb0a3d049e8c0fc128565fda25a821528bfb08010fe885f44118237aca4fec26c42e120a8b14c8947b283fb09d7377e5fbf61c4a435d04845bbf6a15a72fca77ec301c1c8e3a610f7685e241c264ae117f082acc459572fd8509926f42e861f4304618330c15261f5f070e85c4c15ee0c05057485d84875a547d041f92004b8224dc504ad85f6c1a0e0c2723be8278c86fa0bfea3bec246c2e361f1b04b9833cc2de60e730b659675286fb2dbf1f23960041826507d064a929f4191a2fcb39dc9e734fb820c47052382cfc10b60a5b049387aec537e51bd05b787d04d75a37e304f282c247a662f28a53ec2004e5da094304b9839cc2dd657bd05c095d74670e2a90aa3ec3a34e5da0973073985e2cf1da52611f319d182a0fb480126e28b6fc12b617db06138f91c977a0c12abdecb1a4cb9a16af0b5182cfc3d627740a5decbf2ce77279cd3ee08311c148e0b3f042d8296c124e1ebb14df946f416de1f411bf192eb2937b0abf345e835daa37b0c010bc4837b41c2617410bda832841cea1f3506ae82af41ac6170d068685d4c9e020b6d0b7a87f4c114617c90bb8832a2997b178b0425825cc3ee608cb3c5ec25acff0158bd999e94982d17b1761285e522f61a0e095b2b2e542f6100a08013aee8280415d2763d319e881f41136099b04b985bcc14160a8b062585c24c27a0b08b19ec2004dc7a098b0fb98242c17d66a5d0fe88230419823674bc9ec2e242d9209111a2082744191a0d50b09ec2004171208c104588e352dc7b17092fce82c22ec7b080105c482ecc587a435d23a685c24161216c10460822c4e7ba09730bc587b2c14d616c9071c87aa413a20e0b04858342c16160b730fb9833cc2de617cb04558306c16361eab0ff582f8c1bc62d6b11558259448d63d28b9eec2e24141672ed04e8832343d520d511cc785b22ebbb0ae93cee9a0b4cdba72dcbceec200414d6096b05b59f73412e61f730b798282c1516084b057982c24b5ba0b80b36ecb0f4875a6a5d2b5c56b7617120cf12c0e85b22e5bb080121d695374aeba0b8107399d8b412e66a5d39765537615160e8b04c58362c86ba48cd04b982dcc3ee60cf3352e839cc2e960b4b048585b2c98c1575d840082e242e120b09049082c84e99a083904148bed41595435d854582e2c4ad609730b7987c6c17c63e6b14355157617121709058482ac419e216c90bc5825cc123630e906f183274147a3fb0bb2ec256c84b1565d8bc4822ec1c8e65c0bd2ec26b43f255a5da9f692e72d4bb0b89064683a34a7da4b9d1ab197ab416125f9d15289b4b43ee62ba30ff98242c80ba6f2d24e682ac42d920c91146a501761002581d3ab657e7610020b890b608230411620c391c5985b241596) (ReplayFast.packedGroup 6 0x78cb0ba187d0c15260e9304c985cdc3fda0d1305ff85b8c12360973073985e2c180a333d17b99f70af19709d734655632e15d27efcb465c7cfc157e080527a55432e2f120dad195082db42f920d71111b53d2e19a20def3ca59fc2cc696534b36a59612c9096734baa0087bdaa697178d216958d2e18020ded3f259c52cda970ae9061296ed4bdaa43ad3bfe96972f29717a120399852c2ec2714bb69285e34b5a9614b8600837b4fc970c35051a9b92efb16169ea725c30041bda0cd130e1828243d7e67b338259762c1a320b1904cb8303c1d1e084f06029e12c80e60b0f3281910a4c5b1784bbf859612ed98a0d4f2425db494e329704b8600837b4186a0a350fab823bc3f3e0d5f06029ae2cfe1617a10bc6922f412e96b8b8b4f9b314fb160adf369285e84e3297d8b842694712bb17178d32855b62ea516790b230182004beda17d1062883944a5a25a8b04b9827ac12862fbb05818326c13360c9d05b985bcce9420c0b06259022ab517080107398202c2f16408aa945c20041b661f95103e8bcdcbeda089b064d8266c12e60b730b798282c18160c4b0be8831441ca2408bbc9e82e02fe1764a1358587e5440fa089b04cd825cc2de60a0b062594982d6170a1322818ccf42f160c4b2bc0825cc2de609eb04cd8ab6aea170b590f7882d12ca17080528859382af2170a0b0585825cc2de61feb3c015442ea7c25400b085c284c80125ed50fc997fc4f8114e0b850997dcc138a08d50452834942e4a440b06be82df41b260b93071b85fb412de0a4304f5837ac17d639f70ff55102ee0160bb3044f82adc1afe6ed2b805dd3cc13ae4ff30fba9bfcc1bde6472b7f9c227cbb694ff3b3f98227c84e60a3eb3f9c2e2414266473055285a943d4a0c49064985bbc135e0a2f36da93bcc5ee6086104b0839cc2ee609730fb985c2c1c560cab048d8212c1762085506f18298c491d4ef3bc4693dcccd6a08cb056585b2c12e61f730679829ac2dd60beb0b8d8250c64360de326fe8320ae9e70a130bc982f5c1afe0c6f0f978c4dc1236171b04b9833cc1ce616cb212657dce3e7e0def2cb953dcecee609eb1624901d2cee70d4304a1827f44b820a6b3696825cc16220a0b04658c8841ba15d73865585aac12e61f730739829ac15962f731751565ce1426727306be82df41c6e0a4323909ec8413d61feb04b985bcc1ce6178b05858ccf494e660b50bef529ce5ee65260b939c275cb0e678732139d92845ee662e1228194054667974739a5f831544255647385d99160cb7697873a390976d2b0e70d9505ca981ccb08a6d252d6a581ce8a064073b2508bdcaff6717890fcd8ec2c5ef2085b063488e3acf67088d2b2e8256c1cb6093b06dd87eec2df60dfb06838361c2f0e174706638309c100a0c8d0746837bcd36559b38fab95002d3671f3f04eb9eacc2f42776d064797acafd670e65162857ace9d6608a52b0053ace87860abf17b99bc8cec5a0dbebd59dcf4c3f2a0895074a83654667a2e370bc58212c189609730fb985bcc119609eb0bb9825ac13362d3d3b1993ccc85a64cbd1197915b4a8025bc3043753cce114a4b33061c820e46d464cbd119787c64e6654b338b4f94582e6670c0106f68384cac020a35071a829042f3a776d05d7824bc1b9e73b92f869e734188e085b0b638249cdfc6742d0ba9835b413060e0cbb19c30041bda0d190b8c82c3cbe1a79cd06238291c10b60a5b04938229cffa60d4f0452820e46d464cbd1197837dc2fee0bf7040a96b8c95c624632e718b0faffa70a13070982f8c1bc622ab0fc9838cc5836175305fb87eb42eca3b2ab9e9d8a4c138a08d5052a82d54114a0d250b9290b4ce3a6084f05fb85fdc1a9e788d05d999e4ae3a70abf24299514c885276d305d99bb4e40fa5e310f575db4ee7725f0d3ce68311c148e085b052d821ec124e1ebb073d9934a85a70c0106f682e0c186a0a3504ce85e74af9964d3a46987abca80250113b2682cba91a75e312a00830041712178905449c54c2f921fc904369f38c19520939054885d041b421ea104d082be410de788d335a932f4119635ab0b64825cc105e09e5052887f2c51420a59067c5c54e18020aa906f885d04149a2abb043782e241bda788d335a932f46b5616c90b9f836c4cfc208b5144890f8c73160d5d0b6782f741d220c78aa29c5a7c147e716d069795004de465792a429c32241112776d22c982afcde464793051f9c5b41a5e5793bb1699e4eeb5a66b4a3c9c30042f125f0d3ce685f24188e0a4705b68216c14b609bb0443835a416a217410410881428b270c010bc485ca43f620c710ba083884ed264e9304ff832bc17663436a749dbc8cad2576938bda8fd3aad275a93254987ebcfc9a176ead49c7abcac9a0b2ea549de234451e35ab06df58a4e1802178906f682e0cc7c60c35051a838d412ba0d5f042082904133a179d0b4f9ddb41cea73b92f869e734188e0a47073e8216c14b616c70f5d9504cdc261f09218985f241a5220e0a189c5e241c260b8305b683834121a09030bc887d4414d20dcf056c8360c2e661ec505d78296410723ae31b235b84e2f120e893d0985f2416da1fa904865e84e14261fc904369f38c3e9e1f9915de87d4ce85a092f2f18881f4fdc61f92aa09c5e24178a1fc505d7824bcdfc60e8905f885f2410da7ce30fcc9d0b457796fe38bc482e0c10e21f090be482db4182a0e0d048687d4415b24c2d06c158f8e191e6ce2a1f1c2e24142608cb066582b2c12e60b730fb985e2c1c9616ab0b64831942e220855049483794f4b97ee385c485e9411320c391c5982b2c2d921f730ff28c32ab5c70bf1060a82b1295c7178904388caf42f920c1512315f38e13226962ae71c2d946cf96ce3855f945848ec574e3852c820e411960acb04b987dcc3d961fcb0b55828e4e0e960e3844d82a6c12e61f73046585dccf1797763850985e94113247a2a3b1d658c2ee61f73054d881f4a8024d63220896f0cdac608253b165b58ebe1a0a3ea6b1d0f0cec5a0a3f0bb79ca04f11a4722acb1d5004e2c5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde913209aed42e760abb04ad8216c2eb60e5b0bed8341c1b0e17870ba38311c3e4e767ab37dd1f14be1a656b2e089f2ead5f749db04ea9aed412b60e5b06838361c2f0e17472808935acc96a1761227dc9afcc28578fb8f73830041bda7e7b37bd830d4146a0e7705f4981ccd7156f7b8bc691dec17d26f6b0bd096ed28ef709b735bd981cc12ed6b7b8fba94decb576656aa9bdc27541bd2264135da85cec1576095b042d85d6c1cb617db06838361c2f0e1747062387c9cecf626bf32395f9ee111a0e8d333d82fa41aed767b86009b4ec1c25667bb2b596aecc4f6169f23e28256c1a0e0cc72169589eeb8f60b0f2af09276ab8f70c010bc4837b41c265c1126e28256c1a0e0d870bc38331c1b8e7abb048c82c643f020d9d0fce97c34bd7646bb0b9a836b4fd760a4d1e1e82b3418e2097106d185f2418e61fd305e982db4f39a4a9105238296c15b60e7b0443836445fd617b9060683954e2757ebb85c195f32bd7766bb0f8491aec170617352c2d59aee787a46bbbe2687c3af577540124ed56aee1cee09b704bb9276cbe1a5c1126e29f2ee12b60d0706c385e1c2e8e0dc7325dd74ec1802178906f68384c2f8217410bda832844d7e173506d69e044149a669104ee835742e7a433b05b685f241a520d71254882f4c1b45433b99509cee42e195d3b9e1e89afada77173506d69404411da0d6d1e1e887642ea617c10f5182dc2e277178905768311c10b6173b04dd9700adc77080105c482a041bc20be105808252486ba1761161e82c2413a20a0b0485825cc3ee6088b0ba582b2c1636083906f183514447a08d8b41dc2e243f121f91336d540ee125a0d76b01dcbdccbdb5403b844d8326c1536097305b987dcc11961f4b04b5830e4107236a32a6d82362e7b70b8904d88a1c41c120af10b7885b2441ee1fa506c25576e180217890598836241d2d59db8fde9a76e144a49dbbb8d995aae3b70a7320845476e10020b8106488348413a15edb840089404107276db854c8326440fd66db8648827428db7779104ad9aed2b5b70ca30be087b3295b70a0b0465827ac2fa21fd1041c8250ce12a0e3d3d5a5d36ef936656aaa6dc20043e421759053a82b74193968db84008262c15960c39202085b0413e26880afadc2484d1016f5b840095d6c1711775b84ad8236aaeb716c9064887aa411826880adaddaed49b896b5bb1ad8d06cc94224d1228158d6e14d6096b05b5825cc3ee616f305058212c15e6455b926894982f2b71fbd30395656e18020ded061a828d410be0b5f37255056e2f1216e904f485f22dcb76d8b3b018bdcaecb709b306d982e5484b5465b96c78246cfb8609730bc58ccf2e4b72cf710ad5496e109a3ac3073a5096e3f2a610abe2dc226c153660e304b987dcc3d9e08cb0bb9825ac5d45585b873e82dd2d0b7178906138389c5976095b0bad8391c16763a9ab7cdc5e2411760c0704238391c5d5e17c8bdcdc7b9414b20855063285e945625539b8b55967ac3d55439b8509829643dca08553ccd87e4c745608831f388310af337290105328b0cad3370b25040a91482e3370801071e834f42eb23efb197d829d413820b80bb4dc39cc7df63b5304b9838f44d515a9b846582b2c12e61f73053582fac5a7a0c9cbe4dc31d4ee36749ab64dc227c14e6649aba4dc81841b7e649b8bc69826a893764a117b99fc2ab13740411adf830bce1370c392d8d820e2c137565d29f08256c1a0e17472b3653c6e12b67790bb8dc2b8c100a471ab38dc7e9410a9471b855f9b46af6372f732c5e56c6e50fe0800b58dc30041bda0cb5055a835742e821751104d5746e2e0a0904b68dc5e343e7e0b89050987ffccbd60a093e7582b541a4a172504eb92dac1c9a710104ad8396c1a0e0d870bc385d1ca0222c5f2df585a943d4a0b1f062483524135e0a2f220d9e234cd6a16cb0679831ac3f99441b97b98258410c20e7306b985dcc12e60b730fb985c2c1c560cab064585cac10960bb123fe9d42c491d5bebb7b58b63c16de091b058d85c6c12e61f730679839cc2f16090b0b6593602cbd709d73cf5517ae6c420d50bcf5c37bc83d559eb84b987dcc19e60e7305658342ccb4141eb8f5f89afcadd66f6b074696bac12ed56eb8bb096ed41d1a1edf2d75d3714eb8a095b06838361c2f0e174720085f3ae141209d73fb585cec1576085b0bad8311c3e4e2c0123d6837bc3d7e6f6b3e269e73478bd7f6bbbb591eb496d56f6badda9b5ac5ee5776b96008249c164e085b04ad828ecf5424b6b86f787afcfad62f732eb596ed2fad76d6b2eb5df1341c7d6d6bb250976d29ad70c8d3b018bdccb769656b840082e249c961eb306aa87d5415aa1ed51600829cc3f660c73113a8249c1a4e0b270f938216c14b6095b0bad828ec2d76090705c38231c3d8e09fb05e38396c1b0e1747055d95b2c111a0c05064683a34ea56776d29d5838c412621f4904648265c1c6e1737055b82b5cb1965011054b82894fc9a1ed6a9d5c36fc142641ab06c982e4c109e2d3d0bef82faca0221f730512834fc163643ad05f1823dc104663aca0d5d9cac144a56ab2055837bc3e7e4582ab55c284c1d260993070e8b63c107e5011048d85c6c3e360b3f04b9833cc2de60e730bc5829ac2d960b8b198391f5415ee2967300882dbc1ab23e8ea055c7cfc1bde762d27658a59c10de75ad298659cae18020ded048c834642e320c0f07478393c1b3a1f9d058782894ec5a2f7323155d4ae18020ded0bd090b4cf8560919068c85c64132e0c0f07478213c1c9e0d9d0fce8353c161e0a253b16918aed45617f70fb185b12d45775ad391099ad413ee0bf728658c92af857080105c49c0ac1c6209310fa4823241c6e1737055b966ccb1960a96b815d9f2c17fe09ff06bf8227ce6960a090574899ec875a6a5cb3e5d8f2c144a53cb16c79500415ee0ae923be54f2e3e7e69cab1e5cb4f413d60beb2a00825cc3ee608f70512839cc13160acb05749d182d3970b89050995004144a4ecb055285a9410ee0ae932fe53b2e1aee0ae930a155b2e1426) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc05361b82eccc46e1fbd2b90588deb3b60a77165f9ec82b86f4ac5298b5b0de3e7e0cdf044b82adc13fe0bff044f87bdcf6421ebd35c8828fc44be7296a01bc28241b7e0bb30b739af5c17aa1f5704778357c3ebe56d72cad5af5e1b3e70d6a5ebd375c12ce1f6f04778227c176674d7372b821da9baf080105c49c75c1b0217490fab838dc156e7957246b5c75e95ae0bd50fb38357c3ebe595b056f82eccb5ae56d78f9f830141d1a0ae935ad56b5e3e7e7157073b52b5e3e7e54d7058e85c74182e09ff05d99d35ce2ae08f6ba6bc2824e1ad54d7bcab9755c2dce60d70f7b829dc91af0bb3386bc99ec3f7a49dab06bc7cfc180a4757044683a34d1ce0a3f054f87ef4a7cd475786cf96d5af6af1f75347356d5e3e7e729729ab82134d1cd53578f9f828fc1c4a1fbd325a5755e113a0d1705ff82bdc17660e25115f9d36af2af1f3f05049ec84457e4e56b8abd395c109e0d5f0b7f9258413fe6e578fde9ec829caf7e1704df830041bda76970ff48346416320ba704cb8243c18821f9d0602831d4f0ae0d4f0fde9779c161e650326d35e15eaf2e1ebd382b9ca5cd98970578446959741d1a685b04ad82c3c2f8e79cd16509465aaf2f17892ef382c3c9f0a65032b2e9e7348852728104ad8351c1276175b04c48281cf32e17c9070a87ea415f179978bc487b24612e0dd5040a92902a32f0e1306098204c42361753067187f4cd3357697ae4b82f543ece1f57070783014b2b64a9787469ca5ebbce3ca30535825ac8e2e0b6aae4bd8c5cf6421ebd36289c25c111a565d34369625e12b60d070ba396db2e12f2cbf35c88201479461fbd0535825ac16d60897051f82adc8e2f09730fb985bcc1416084b05799ec6aa62f333d3cad58c5e655e6d17268b85e34f5016d178bc69d1ca9a2f6f9b04ad824ec2f8e0c270bc683624131234bf062a820541c2a4e16a08bc7c9ccd817e1784df8323c173e66e0a70bc5e241c2617c913d785cec1576085b0bad87fec3e4e0dd5048a85d4ce4b617232dc05b05e15165b213dfd5d05e11760c0705939056cdd59781785e2839bab02f6f5b0fc4820a4beb65a8aa80bcf48450e20a133a3692a9c1a86094312c085c0cd7ce2d810f6996a6c7e896be7850987e4cba46378ea9f3c31d4bbce38a7347387b7abbcf0e8d224d5b79ed0760b80a6f3cf28c1b7a0a6b0735825ac16d6097305b987dcc2de60a8b0465832ac2e56084b054d82bcc50e2207d1adf9f39c1c1216f10578883dc7a8252e785ec87e94128a0854be73c2004171216b1065882e042d920d591a598221417b158e7bdcd9d38ad1cf5b673fb39dd9c14e645a72073c33548db57f6786b38255c19de08052eb35dd9e100a65a7055b8337c112e5d66adb3c203c151e536732d38253aa6cf0a7322d396d6c19aa4f1aaeb3c7cfcef4e0bef24b382714144a5967053997e9ab2cf267b05f49375292cf4ea727339e99c1cfe0af705f490424cb4e0bfea733c5fbc10ee0be920849969c113d7a67a633833548b4e65a705bf827fc3dee5b5b3ae29704412b65066a633d7e9ccb4e0b7f04ff87bdcb6b60be904ad9fecceb8a5067849d87af4cad66f233e4d57e9eb532779104ad96d6aef4f0c2505f793a9ceb4e0cd535da8256c1cb60d070ba38309c5f7e67e10f5e836fc9b4f0bb321535d69e8b4e55a786df9969e17666aa6a2d3c5e241c264a830556827b4188e0e47042d8256c3f360b4706839df329d4f1eb304ea829ccd54e0b7f3ae287af4e9b56aa78fde90a9a954f0cab2fd685aaaa54f0c8d372d58a9e3f7a0dfea153c22fc1b3e088f040082e2414261f3f261383294154a16a504b38395c1aae0c0f04778287c163e0c4906a49f89c2f420c0533fd821dc1c4a0ae9042a832ac155616ab0f55825cc16e61f730679839cc11160a6b0bf982b2c1a16603b041c9476c140268daa893d95ac179a510704f75f89e9c4e087705f49a76a9c4f0e2524ed82da413aa6bb504ad820141cb60d0706c385e1c2e8e0855225a94044179a09eea613c30041bda61c7061a828d43ece1f57066b82bbc1abe1f5f042082904133a179d23e39656ceeda09d51ede9aed28f8f79c7073b83894100a7e4704cf836b49b8e09d50bf49aed4eeb61ee0a6e3c2e0c9b8a525b04ad8331c1cf979c7850482fa42dc208050512999ecd71561c785129251c1a2e1737045b8393c2e3e2d8f048d85c6c3e360973067985bcc1ce6178b0b6582e2c818e49db04ea82fa4d76a0af704ad820141cb60d0706c385e1c2e8e47d5280882cfa818f0c0533a3995acabc20af705e69441c167d674784ea82fa41bd2264135da82bdc2e760abb04ad8216c2eb60e5b0bed8341c1b0e17870ba38311c3e4e767b23ea82cfa928f0bef04028323cc08e0dd73d235f91e179a435d3b16820046b7e726d33e692fec17017a478b739276c16d209d50bf482fa4d76a095b072d8341c1b0e17870ba394044e08e0e37169e823dc1a7e0bcd21d65c11e13ae6afb3c7d5811e10020b890bd09a21c19020de105f082a9c182e0b0104a49161cb8224dc52f869578412b61ea706838361c2f0e174706e382ba4c9766e3aa2c3c2da413aa0be906f489904d76a09d10f5385cec1576095b05058242c10b6175b072d85f6c1a0e0d870bc385d1c12e61f73062387c9cecf6088b04c582b2c16360839135f8378c16120d4504f85a21ed20e0e37069b9d41c13aa0be906f489904d76a08f70b9d82aec12b6085b0bad8396c2fb60d0706c385e1c2e8e0c470f9398f2c179a767b069f5d41ecad65c113d5d823dc179a5107069f5a41e3fea0dd735fd9841aa20f4881337d5841eb40e560732b597044f5765abb05749e81aac0f0b6905f49e3ecf40f4dfb2dda5681e10020b890718824c4eff609d505f4837a44c826bb5054b85cec1576095b2c658216c2eb60e5b0bed8341c1b0e17870ba382f34188e1f273b3d87b5aeff75c113d5d99beacff70be92e0895002f7f70a8b153d8262ad7f717e93dda52fee8aba08e90bb48a1c4e99a178b1224825cc63a14dfba27d99bec13aa) (ReplayFast.packedGroup 6 0x38a73ccf8223c17de0ae906cf96c7af33f719f040787adc2f1a7eaeb8cfc367c17de1f3f3a4f82da498da5f3731cc8ccf4111a084b3f57959743ee6097704ad85dcc12d648011f23977f47946689f265e87edae93f1f3f066897cdcd132088d3f57835dad13f29bf3db687c9c99422640b04fd7cdca54e724ebf8fc5d1ce55d5f1faa0098abc1cb60d550faa87b5412b67416bd8fc7afcb63f5f37260f82234191a431f05399f47a863f6d1f3e8fc36fccb4e1edeb68fc2b8ccc3e0cd513209aed41576095b0bad85d1c184e5dfd1f2387c9c537e7d773b0f9bfbcfe5e086ebb0fdc93cf83e172eb30fd2fbcacba095b072d8341c2e8e2dbf2e0f9c93cc83e7c1faf1891bbab83f0a7937f797bba983f1f3f20049b744e5ed641fab2e8256c2e8e1edf3ce68311c10b609270b979007e3e4a5dfd3ebb8f91adfdf1f3f0421881f411360a9b04b987dcc1196177322bb52fbee202095b072d8341c2e8e2dbf2580917bccbde1f250b51977f2cbdf78110697517be3e7e5e313c08881f4ff5e0bcf3e3497bbc960278110f6f57bbe3dbe68e72b4782c94bbfa438f1f2351bbe3dbe68e72dad8256c1cb60d070ba38b6fca6de78112db78311417120a130f9f939bc1c7e097304d882a2c11960e2b06559a204e2de5e6d157182bc414460dbd107b87e4c71660de53abb56dbef55e5dfd1f239edb410dd536f866a89904bbfa3e47055d87b0c2eb61f2714df99b049cde097305458232c1c56716f8f9f821bc1c7e5e6d06de8f28c45a273daa737c7cfc1ce6178b0f65829ac1c723ca328f688cbcbd5e086f066582b2c16e61f730bf985f2c1216776334379a20455c60af12d455a1be10020b890f9f832c42d626de70b645febed75e0cd513209aed41576095b0bad85d1cbbfa41171f235aebe18020ded29f09c404e95a095b26568341c1b0e17870ba38311c10b61707074385dd4d6360e750b5082ed42e820a4d3cbb5fabe114a7160af57c32ac2d5609730fb9839cc14d60acb11975eabe164a086ead57d85dc15c61ebf34575cabebbfa29bf1f2358abe1c2654012b8087e6c1cb62347042d8256c16c61fc705938ccdc2ea568af84478367c100a0def05cf8323cbc5d7f2f8f9f8296448267b2f074a8a1c411d269f732205ecbe3e7e5d2f041c9838cb2ee406d0465825cc3d96439aae97c7af4794608130535835ac3f46097306798232c19560a2b052c87b942e8a0bd92e8d82152bc5f0c752907822349dfa095b072d85f6c18761fbb068385d1c2f8e0c270746832341802178906f68384cac0238532c00977f47c8e2dbf0bd087b0c2dce71cf04bb9edb4fdee79cd39dc97c34188e0a47042d8296c137609270f5d8221ca37a178105e087f0410120e7505da8338c1aba08b30f998c4841bea42910606821b4b80571cf857483094157e438f39278275c3dbe44293db69fbdc2f9e1f3f246787e0c79460a6b04b5825cc3ee60cab06cd8212c1536086f2c6782154174a212b0fe490d02b19f1f3f2776838fa919f0b890bc48384c3e7e086f3220965dc8a9e16e504f2837542d921fd30fe49e734be1a0c47052385f2410b60a5b0fa8826ec124e0ca705fd93ab4faee0ae4a2a7c37b41c26085505d2837545622212b0459821b419c636cf04f685af4188e0a47073a8216c14b608b5074387aeca379724f840082e243e7e0c9504ca8210c40fa2ed3044d8326c1536097305b987dcc17e60a8b04658302c2ee6096b041c830e4a71e7e1d344085b0417020d210bac82744193a0829054c9476aa71f080120c782e22871f080105c487cfc14f25e8f0421881f411360a9b04b987dcc151608cb0bb9825ac5d46418f8718824c4d1015e8f8f6f9edb4fdee09d72b47c7cfcd51e7c5b25539639c10dd6a8f84008300417120a130f9f85e0c79460a6b0735825ac16d6097305b987dcc2de61ef305058292c19560df304158212c13960a9b05799e43c2da20851052882e042d921f41045885d042d420e75049a8370413b20c99051c8e52c5a961ee50fc99facc3f5d790f8400830043e7e09d12b0785d041c420b81048883444e5820a390b8a823e2ac1f08010fa0822d417020e75072c8ab8c1b6a08a0a907dbe842dce080105c49afdc1c620931071b85c041c925bf73c07c2ba43e7e0c250bb090024d10217d105458262c12e61f730405829ac11360beb1e519b05c8bd55bf7a4b082a5ad7ef63f729fb83094e3ed53f786129b312c7ef41f724fb82afc3e7e2ca320049b7443e7e1f95074a823a4daee69f7b9608f28a93ef4f8538fbc7cfce52e4961047b507de157e66f6bf7bc37b419460dad0b9a835742d7a525ab37bd6bdc15d21f3f257b56bde3e7e72f7257bdca5c9f0972f785c487cfce52e1761200487f442fa25ff13e04881f4deee3ca30535825ac12e61f7305f982a2c10966f5b1a20820a4cc216f77840082e243e7e50153b4d9968411960ccb0b65825cc16e60cf30bf98362cb02d7d7786f6983b41c256d778f9f9da6ca02d7577b38d85b22aaef0c3938cd900ea8aef096b33d65e5deb5b60d5cacbbc32ac2d5609730fb9839ccaad9617785c48284caa6e17a106479cedc2d4a0967072b87fdc3ede08ef050f82c7c113e0c050bc693bf412b60e5b051287ef4a802087705748e3cc19560aab0b5587aacbae6097305b987dcc19e60e730ba5829ac16960acb06859449cc07625010b7783a34a74173b786df82ecc111e0a133f5b8227415260d170b9b87fb41a260c750602828942f1a22bf20db83a34cb4e083ea0dbc7cfc8cb57eb7a05b85c74182e0e3706af85fb4143a0c75060285e349dfa095b072d828943f7a5401169e96a6c11ee09eb0ff5820e418720ae904b985bcc1ce60b0b3a83946841d1a17dea05bc31d4100a6f36af9bc7cfc952d6f378b738275c8e6e1edf04269969a8e6f1f3f07468367cfe16341b0535825ac16d609730fb985bcc1416084b0579962f2aa6f0c8f044787cfc18ea4bd7201b968dc17aa1f670fab823bc1abe1f5f06e79656c15be1ff9074682eccb86d7a3785d99676ab46f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4dfea1ffc7ffc3efe0cff0bdf9d7fa9bff09bf3affc2e2414261fff3fef993fc194a16a504b382d9c1cae0d570ffb87dbc103e0a1f058f9ed5c2dde08052d7f9e8dcd9355aff85b48275417d240e7043b8227c184a0e8d0bb082ecc3f7a38f329cd92b6ac9ff1ebf0fff94dfc2e3a1f1d060b8385c1c6e0d37048f85dfcf6ae17df04029adfc176659db05b482fa4e9be08f6b5bfc27fc14e640e7324d54dfe3ffe1f3f329f87acc13660db305d983254132a0b950bca87e5440fa2ed3044d8326c1536097305b987dcc151608cb0715836ac10d6081b0b9585dcc12d6427f06b385d9c16ae5a3f060f509fe714e78bf38df8223c877e53bf1e5185b9c1b7e080105c492efc1c620931069885a9cb55e4109059287c94152e0c570fcb8dcbc1c120b452f808c7fc12454bbfa72f991848e7d53bf84739926c19bd43bf866a82fa41b3e59bf3bc88256c81be09e10b539d97c134d59bf864b8225c156e655eb8dfc28c4154e0d97046b85adced7e0be93b2f83a5aed7f3ca3355f82c943e4a08a52c4d83a5ad57f683f1c2999eb46b7e40410bcb830e41072709b052b9c97c10ae0815166582e5af17f16d5046a934fcfe7e0a3105538235cecbe683ebf9fd3cfc11ce609b066f53cfed67e09e10b538325c8e7f779104ad97cdcff3d6b3fbdab94cfc987e60dea99fc2e242e920ad7055b83a3482125f9ea69fc5e9c1b2e609b04a7594feb87e08050f7385b9c714e0dd73dab968fcf47e088f06cf9f77cac7e0a732ced82adaac7f5aaf04e29b37ce9b57a3f85f49c8fab47f09570407833bce7bd723f84478367cfbbe0ad7074697e7ab87f17f90b739d0fa987f649b044b5d0fe1bae09d704478e29c3dce0d9f39ef5a0fe2f121fff04e4828dcabb636730b5b5ff7e2f1a1fff0bbf823fc3fce0c3706c78207c18be0c050fff97cdccf6973df845f94f7e17de60df0bc69f77ecbbe45deaeefc382415e216f10b64883dca5cd65df857496e7a8bbf4adf05b48275419aa0be913209037c1576095b0bad85d1c973e1f2704bb9759cab4e401f3f8f85e8469ee749ea56fd7cdcc5be55e106bb58b7eb3b65d6706df9c76c12ed6cdf8f5e9fd7cacb974df8f9f83a34524609eb0ff5825cc2de60e730bc582c2c8ab560df85d997d7a81bf09d535da5fd7ea7c25896afafc7cfc3d660c9504ca82e543f2a207d17698226c153609730fb98232c1b56086b0bb9825acdcbe0dff0bff82b7ccabf795f2e2895682f2bf088d38af82fa4ecbe1ef6b8afc897c131a0e8d3f969759cb73e734ab72fc5afc9cbf09bf332f5d97e49a23ca32d2f5997e7946525f1adf9697ecf5a1f3f304f9d96ae4bf76db04005497e84be098d382f5097ebc622f73307185e34f842685f05f49aed43f6e0e773b2e85edad0bf1fff0416995aae0bf1f3f1579820e4ff025576bfcfd1f1415cd5f9f840082e24be6e0e31049885c041c92780f054b56e7e184a17613d8f52e7e11ee0a772f9b54e7efe021f9ab1cfc5e843dce6d9f05398e29adb3f) (ReplayFast.packedGroup 4 0xaf33e738a1c440fa5ddede40c7b9c2d7e8c816240826fc100a8b00c640c7ffc2efe08056680a5804797de4818402b4c0349030c7f6240c20159e01848184028323c157ecd011e5f8375c2d7ecf01055f830059a02808104a087c5c184a087d4b80602063ffe9f01067f8297dde019f0184dfb9c03de03087d061298ffb9e031fff0bf3820dc2f7e097f738065c061c2e63fef380fac041bce17d7054785e7c10be087f073fa5403d603088f0f5f85b9d16030abf49808367da603087d668064c0613ae0b9f56808367ca7be5bff0496bb4043f7a1ef6f680ff8041b7dad0186cfb34063dce0dd7044785afdca0238a6ca80c31d59201e50184ebbe4042dce0c7547007e4061b9a16e70716824b44cf6f1015100724070202fe0178007c4061b3e0c756880c375c714e16bf7f00940ed1c01810184bfbd803fc030abf04478e29c3f7a16e72fff837351c0309bf3fff7d8061bce17d70bf7ae8032c031fff0f9f87c94164a08af26f3839bb74031fff041b9affc2f7dea018fff828dc183e0aff0fbbaa004114a0b2d2f8f9e05b44030c750b738275c191e0dd705cf85afc1b7e0e130fffb60041ca60cff0539838b49bfe5fff0b7b82294a802539f2f9676007e0025bff2fffaa0063ffe9001045287ddbe0031fff0bdf96ffc16fd900186df87ffcc7fe73ff071687ddaffff0b9f39ef57ffe3e7e5f37295387cfc15d2176106129850c983d5bff87169cf7ad7ff177704969cf7ae7ff0c75059698ffec73e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf81642082d0d530208fee420c7ffc197ea5810496b8104157ee480f020c2015ce0216f70716bf8042ffdbf818fff825f412be1eff0fbf820159a020e2d31536de078b0216bf53c08263d4901a781864787ffd470208d7051b834dc116ec981074b82fa4100a5f37668087ef42d6e0a73210c68e063ffe95810bbf823fc19fe0817062f8297d93020c05668087ef410faea0121ff656063dce09bf54c0696062ebea980e2c0c7ffc13c20aa705d387f9c142e0b1754c0c2015ce01c981860085e25090209c50647af20416820dc9069b82cdc17121f3f0402b340410fa1fbd06de8f28c2d6e0a6b0735825ac16d64dff059287c9412e60b730fb985bcc2f420a57042b82a2c11960cab0b958212c1536) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa980f920c2e243ffedc41051887d242d4e0997061b824dc3e6ea980ee20c37bd6f020c8f0f7387ffd70820aa7046b828dc1a6e08b7063a838b42d6e080568806e1063ffe) (ReplayFast.packedGroup 0 0x3ffef2410ff485e9c1b2e1ff706c787e3c149e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 65, 86, 99, 113, 168, 193, 201, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h65, h86, h99, h113, h168, h193, h201, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b43 b49 b56 b84 b96 b100 b103 b107


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6c0fad0dd682eb076b605ac01ad0f560756e06ac0cad0456802b07cb60f2c072d0d960596f01960e96814b412583ffb00960f16838b018b70d160116870b030b6042c082d07fe03fef86ff02ff407fa1dfc0dfd817f067f413f803fb87f303f343df83b9b06e602e682730073787b303bf40d9a1acc02cd8733033340df835fb823302d3406981a9b04a600a6879303937e1a4c0afd017e8713031361f8c0f8d0dc605c6e1d8c1cfd04c600c6c3d180d1a1a8c0a8de028c0c8d067e8223002361f0c0f0d027e0386e08fc00fd0fbe07bec36180efa0b0c1b7df05be06868143406f83afb06be02be80430783704be00be879f068360a0c020d073e0406f00060ffa81fd437e817eb033e0efa837d067d704fa00fa869f029f61af402f5013e067afe1c7c04f5063e823d011f600f41f7507ba03bae1b74037506ba815d021f609740e750e3a043af07da03da80ed43b680b6b0f5a075a81ad06ad7055a0e5a801f022d607341b35019a069af87ef078d41f7a0e340635828d010d400681fab86f5077541ba80bab0cea03de827506ef782ef00ef43b7a02d40dbd816f01d5436a816ab826f0355403780aab0f5e04aa879503957e06541a55012a87150315604540855075e002ae1f940f950dca035ec1728072a1d940d95e1abc059504ca87a503a5606940abd054a014ae02bc1c95064a0e5ec1978092a08940f15f025e0d8a822f401781a2b0f9e028a8245004570f0a079e81cf0385606141a15050a0e0af060a0d9e82cf400283fcb07f20df282f900f970ef2019e83790179609e401e50e9e069eff029e0f7283b9435c815cb01720e728339013970472007287d941ec80ecb0db205b280d9005978199024f414ca02641c6583190119410c800cb87e903e940f48374b01d20ed2836901697c1348034a1ea507520352c3548154a02a41ca5c1948094a08a400a587c903c940e48364bc1648064a1d250292009ec12483c4a0e240625c3c78044a0e3c063d8709068f41478047bf06120e1e810941878087b0412041e800907f1707e203e2800f06f160bc403c50ee202e2f0ce200e287b141d880d8b05620e6287f70331702620462803107d160f4407450da207eef82d100d143a8a0d4405458251005143c881c8b8191069141488048b0e220622811102117801107e141f0a07841b8582e100e143b081b0b87a103a140d08150b01420e42832101217f0442004287c141e080e0b0d82058280c107417068202828241004161e040e0503020d02f050203ee86f740408380b06020202820102f7700020ffc83fe01fe60bf803f90efc06fcf817e067e413f203dc0ef980be073e419f009f3823e003e43ef01ef303bc05bc80de07777875e035e40af209780179879e039e40cf014f3809e071e418f008f306ee043c801e07ee7e07b81bb905dc80ee076e60db809b90f5c075ce06b805dd015c0e5cc1970097208b800b9e1f380f390e9c834e014e6093801390f1c071ce06381a39051c011cc3870187208380039f0fec07ec81f643bb00bb30cec04ec8076067770f6c076c81b606b660ad802d90e6c04eef066c026c807743db811b3006c0fac83d601d670dac05ac80d6075660d58055900ac0f2cff8396019641dba1c580c5981b70116435b800b382b703e6405ba1cdc0799833706e6417300733c3b301b32059904cc00ccc09b83d3208dc0e99c0d3001ba0a981f5d83d700a6419300933e089800990f8c83c601c661b18075d058c018ce1d1801190f0c0daec1c3014320c180419e00181fe907f481fa06fa60be803e90ef406f4e05e819e904f400f4c3dd01dd21ae80ae9f80ba02d7439d20ce804e9823a07da406b83abb83da01da436d016d301b40eb4835a0357781570257412d201681e69839a019a434d038d3821a005743cb81cbb05d401d48197036a7c0b5034ba09a90f540754c14b80d521aa81ca9c04b811521f28072986ca02ca4065038bbc18b83a520d2902940494c02503c520e28045dc10b800ba1f9c0f9d81e7008a438501853f820a000a4373a0b9c039d8767036740b38133b806706f243d3a0e9c069d82f200f243538153bc0538393a0c9d04e4024ec11383d92009c1f1dc1e380e3a1b1c0b1d80c7073243a380e93e0d1c051d048e8047078760e1c061d01a40ea4e0d48054904a40d0ec02901c9206480249e1c480c490424801201e261b880b8901c40ec4e0d880a1d02c404c4c043803121c1c0e89f81a200a2439120c8804898222002243e101e13830706c24161006130e8406848142024278042078241c1206081a0982820082438101813820207fc41fe0083b05f801f8877c017c7c13e03de206f10d780578c05e039e20cf004f1c11e001e2081c0f7181dc06dc4003806e3c3ae01ae21fed04b80738c0ce01fda0a700271c0fd838e21bec0c71811c021c400e017dbfc1f60376203ed0ef605d8c07601b6205b009b1c1bd803620eb103580558c39600bda0cb004b1e08b000b10f9883cc06cc60b3003310e980698e093019ed009804f6c3c601c6206301a31f00f60518808c4186008630418001887f403f4703e80de882f400f4609d01eed0f680768f07760d6882b4405a039a306680268803407d4703a8037686bb06d460b5003510ea806a8fc0aa012a201510f280728c0ca034a20a500251c38a010a200500f9186e402e4407203b23c1b201322019103480d48c152005221c900c91c0920112200901f1183c401c4436201623e03101d11068881440244601101e1107080308e1c100c1102080408c00203fc21de00de1e05e019e104f0807807b860ee006e105700576e0ce004e104700070c05d83ec20f600761fc06c03ac20d6102b000b0c3cc01cc206601a61c18c008c20860006187e803e840f4039dbc19d83b420da102d004d0c03403d421aa00aa1c0540394208a000a187c803c840e403a43e0d200521049087880388606201a2105100110e1c200c21001007e0c09d80f8208ec1bc1e0bc003c10ee083700170609c000ed0d600560e02c01f6d07b603b6c36d816da036c0741f86d0075b416820d6c03418750035040ad80a83825b0250402803c83072000b681900690782900090438821e6c0c418210001043f001cdb83e001e040cd834db05360dc082e000e07c04d838da1d8106c002c0c13003d020e800681c3500150202800c6d811b021b439001903c0e0006021d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99307898224c137a0ae30fdc836ac1756080b05058bb2410763f709b14c264c3fe60e0b04058242c1db62ec9061d8a3c26853080b0ff9490a610020d89074e8df241e621fd717e4cafc41a1137c992e4822f41e260edb0bed8202c1e160acb06658a7224b933af111f88a7265de20b0898e4c3ca4192921c985c082bc416912ec9852d83b6c17863ac9845e83c4a55930993186482f0c117a0e4307898932615a60edb1464c202c3fb530c984c98296c12b6080b048587f6c1bb60ad3057183c4a46930b29043c4f52613261ff307058202c12160a5b076d830ec17862e4987898d9261b660ad29324c2b4c1e160e3a9524c20041b120993042e8226c15360e9b04058242c1e160d4b05b582bac17d60f5b076d8272c1616089317788f9c416120f09100482d241e520af1064a82e0418660c050bd887e8a55130f3b065d8341c190e2b609644c2d941e8638889244cfec413253889843c836ac1756080b05058296c1db60c9b05e18ac2611263309866e8217246130993066e8328c15a6250985b283d0c17860879052d8f82610160daa9704c230c109a08229304c264c159609cb06e58202c12160f0b052d83b6c15360e3b18384c02617b208d89004c20041d620db105c0820d415420bb495f8cbdc41a8623f184c98352c1e960ccb04058242c1e161fdb04ad85f6c71e12ef186c4831a43f520b489d78c264c15960dcb040583c2c14b60edb071d8e3c6178628f187898224c15c63f718fe982b4a5ee30d4b10288332c77620f0b066e85f6c11253d7186c48264c1d9209c9064a82d9415a60ca31af04f9c610020ce10bf082e024ce309930ff98382c1616080b048583c2c14b60edb061d83a6c60e30893042e8fec619ba0ca31bd8c2f0c4f630f4305694eec613260d4b07a58332c1016090b07858226c3fb6095b0bed821741786089307a189ac619460ad29d58c3d2c121608ea9958c24746e420ac31ec84b2c6123a0e3d1ee8492c61bfa09fd061f4a2c610020d61077082e027e630e6904a68304416121fb504658342c1035233185af823fc1dae17ff052783c7c17fe0877061f8c544155d2e31849687ed417d6081b04058342c11360bdb042e8268c11252431848e8364c53a20b95057c82b645ba20f5d106882f4c12da0d8306068f7461a7a0eb296e8c24741d860d8d05be82de253a3091d052a89b441d860d8d05be835e24da30c01048e8364c1eba20d105e9885442f4a0e35056c8210410c20e789068c300413860d8d063083ad24ea30f0b04254ed4610020e0b079588d4648420b809ea8c36c416912d5184a6830445b2229910fda4a54612160dda98a8c253454a1215186c9825b419660c0c9b28c226c10b9265186fe8a94274a308cd0fe64a9465e8226c11ae08f1461b16084b040583c2c11361fdb05ad8b88240a3085d1fc8c202c11352f9185e18de4644220dda93c8c2a8c11253b918734830445b22399107844f64612fa0b7296c8c39a41822094d04984e64663220f4a94c8c7fac6323090b0bc5486465d2209da9f48c202c1db52e91850582c6a6d230d9306e18bc8275231f8307594aa4612163291879582d6245230e1d04b68d04259230ebb0bbd4d2461b260cfb06fd83cec17760f4707538285c14aa0e1d050e825b47dc1331185c482ea45dc20a5504b682b1c1c3a0bbb05d34c4462f6a211184ad8242c3fd52e1184f685ea26c23085d07818308a74230f59061183cac4423090b04ad4f0461d4e2c1194408232268230eed05e94904617120d93077d8331c1b4e0c17127082324143a0ba906f68295447c30ab305e94f7861d762de18663829526bc30b030499497862f6a0b5914f0c306c1e160caa90f0c279417a53ee186b982f4a5dc30b8906c9837b417520bd3052a87f9c1e760f469670c3aec1b4d34e186f682f4a49c30da7060b8b0041c3930e1848e8219c17ce0f5d1bb0c324c3f7a0e929db0c5fcc66c12b61876c83ce266c30c01048e838741d4e09a706d383cec19760ebb0bd383c9c17ce0e93064987ef41eba0f55056a87f3278c30d89064a83ca41411246184008362417020b490450821a412612fa18400836241e22089105184ae8673020ad299d0ce084104d23a186c48264c15a61fdb071d8202c1e16179b06e58260c3f220b489b50c32e4127a0f389d50c2a6c12160c3a9950c2e9412e20e6d07148307470420bfa9c50c31545802081d1050c7f9c7e430f3b07534bc861a660c429b90c3bb415860d8c9d90c264c3fe63521136048c8613260acb17a08d48610161ffd04018b4025243091d0fee828f41d253e2185b285ee25c43398118104d8861002340106c44e88612160e0a9510c20041ec224809110c35d410e93c21840082a0415ae30209210c3a6416b13821865d8269a50430cbb0fc34c086132627c104018f7046b020ad293e0c264c2f8608230ffe88f0619e60ad29ee0c264c10063e409ae0c20041b1228c105c0823441ec209311220829a4169126c184c987fcc1c160b0b04058242c1e160a5b061d83a6c4a8128c186c48378450823f41922082d225e83099305658272c1b96080b048583c2c14b60a9b071d8950673020ad306798d60410463e4186a1821725c8309ed04644d9061a620b4107ac4e906143a0e1d1920c27b444830d6d04644f1061712096906b482322488308690568824c250830a6904c8834c240830d7b0bbd83cec1d761fe706d38ae0658020a1c99c0c362413260a49072482b4a6b030cf305818308a730308f307a18208a630308010fda826d41ec20b81065a8302c14160dea9940c2dc4108122818636835341c392c8186f087f543f69248186f082e0271030a0b072d4a2061e760cfa9840c217417020e9b078582c2a6e030829070e49c0618020abb0bbd821043fe20e889e80c339411912d01852d85f0a6a030dc504fe83d6272030c01055d85dec1d1209890ff88d8061ae208409300c5de417713a0185b283d0c18f132018541822941a713c018fbc830e25803300106c94d00617020b4907058242c1395300184f982fcc17a5) (ReplayFast.packedGroup 6 0x8349ddace844129a090e99dac20041b122e9507b4823a419d20a970bc78b0d42f1236351a9a82d9414ca2f7904c98392c3fb60ad3185a8224c2fb60f0b06658eba2616b09930fe98dcd45e6b3be907844dcd61b120ac91bc282f0c1b723b851e9ac242c2f160c309a9ac325411d6090b06ed8224c6cca0e4d1ddc8243a6c6b0d8904c985f941d920ca507848a3541a952c3586c488f5411260edb0bed8202c1e160acb06d58332c16920b0906b282ca4177123d586c48264c45aa0f0906a583d2c1016090b0565836ac3fb608eb05a4835942f7235a9064a48b5613263995142a85f94180a2f55146ac202c1b561fdb13d885ee25eab0d8904c98362c1a960e6b052d82c24154a26550569820ec1c760a0b078582eac1b960bb9059482d224cab0d8907a182f0c2f72083905d58282c1d96245585a48e15616520c30942ac264c572a0ad305b283d0c192a17b91f0482daa572b0d890fed838ec10160f0b05b58372c6ac9399584c982a8c18660ea313b2831c25d2b080106c48264c5a2a0e8104488324411ae1f89042e8afc45912089b054d83c241016090b062583b6c18760893056982a8c7a2b0ea306384b45610020d8904c98d39412aa089f05da82fac2fd61feb040d8306c10160a0b04858342c1e160acb066d825ac11b608eb04ad8232c17b60cab058483c241e2608931b7282d241aca0ef1064a8378c18660c0507a182a9472ca0bc29b72c362413260db104d883b243f460c950fe98e6a269cb080104c982e043fe62671040587ff410063765852d82f0a4ecb0d8906258292c10160a0b056583dac6acb0b4906b28325272cb17d907ac4a5961a960f5b0784836c413621fa29b32c264c6f4a2c6506118e6043fa6344516524b1961b12095b05ad8242c1e160f4b042583c2415920d309bd2c36244b4a3981052d82d6c10160f0b05658212c7e8125a586c48264c594a080b056587f6c16920ad306b28910418661f8b064a8342c19d52ca584c98362c16d60a5b0498891041a620c230411836e43fa60c95041c88e82664b08011d9082e027a4b0d1d058e83c74113a0c9d1a3c85efc5ee22671058483c24738a25c5040083624160209f1106283b24678a0893076d8276c1bb6080b05058242c3fb6093b04758f5c2678b0ca3066e8e21446d22b8507894971666f235849ce2c20041b1209dd044983b6c13b60ddb04058282c12161fdb049d85e2c11d63d71106282e041e22089106184831610020b0105788dde26e8b0b3b055d83cec1d760ea7060b8ae027a8b08d913004b51610020d8904c98bdc416120f090758823046ef20b2907788911419ba0b03107c8224c591224c89a22ca32415a524459b428328c710a0f1315c283d0c1786378584ad89e1612163b85879583d62570b099305698378c10762d85850582b6a6b0b29f9076f8cc12730b0cfb077d83cec1d760b2706938e9426d0b080104498dc142fb608c107858e5e2790b0a2d16f482c9c51023c409c42c3b6c1bb6080b048587f6c12b624889b82c224c2fba09db05058366a660b080106c48264c1cd22205061282894192a0b6b04758202c12161ff307a583cac17022ae907844881610020d8917b8899c416120f0905c0835041d6237790594830c41b16178b04258202c12160f0b0fed8376c16b6248904494a7e610020d890788822441922094906a4839a418620d8b0bc58202c12161fdb06ed88c24112528f9878582d6a61f3275105ad483e619ba088312344bde6101627689bbcc36244c120b489dbcc29341e06357899bccf3a411260cdd04a68d5e63f6a257990888308a72f30ccb07844a5e614160e1a98bcc264c1e863dc11d5082b4a6cf3080b1ff4499e610160a5a9d3cc3b6c2fb6080b078582b2c199627b89a3cc20041b1209810798822c414920e4906db85edc5f9127b9977883c227773080107348253418222299072a8dd645e720e9705fb824bc1e5e0caf0fe787f5c5492362912148e2e4170229e9059085ed453222d909c5cc200419820f4107848e6441a612f398400836247c72243904488324412920d49046b82b5c5f4233590bc58350c52a233289f1cc2004140208d116c88ee441716178b05058242c1dd60ddb122c490e613262ad907898224c1c462ed907848352c1e96080b04858226c3fb6095b04118308c730208031ee087f4c141e0e8f05694bb6610020d8907988330444b12ad98400836241bb617db048583c2c2f160ccb069882c241e120f410458889626eb309dd056e8ed6611262b599bc88308a66b3080106c482a0411220c9104a48352411ae2fa116448362c1096080b07858226c3fb60b5b1e104896650b2080b057583b6c48b3083506668224a50b3080106c487fcc15960b81050783a3c633208930666820d41dd60a0b05c5891041a620ac905a44c6661b1209db06ed8282c12160eeb0bc5820d448823d50914cc20041b1209931f988b5443f6a0b29044882fac2fd61feb040d8202c1416090b0685835ac1916178b04758256c11960bdb06988208c18460f09078982b241b660d410528820e4192a0a2505c2836e41ec93819878982ef41db6080b05cd4ffa61a560b5897f4c268c1126219105664efa611960d0b045583d6247d308bb065d839ea5bd324e1051683aec114d39e984f88378a53d30801045a82a8410ba0b09044d89ba610160d4a9d74c37c416112ae9846083d6265d317b105d887e8a79d30edb06ed82f6c1016090b0685827ac12b6081b05da8b82419692769869583d6276d30801045083a841771236985b283d0c17860a5b06ad8202c1a160acb06758bbc419292e6984c982aac1d56080b06858296c147637b09e34c264c186608a51234c224c11b20edb040582aaa40d30ec905a44fea613260acb06e58202c1e160a5b076d838ec178608931ad4c3d0c18660ad29cd4c3844176a1feb060d8242c1e16095b065582f0c13720b589954c306c1e160cab07ac4b2a61bc60f129a54c20d4136924a986c4835942fca0b4904e4824ca7e530d43199483b6c10160dab04cc87ee26653)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc31c1185f041042098906bd82dec1e760cbb067d8341c17f60c8706b3823241db20e2906b68210c19713823860082e247b8608c9067d827ec1e7609bb06bd8221c1e0e34c304c44f70e1ca20a7104c4835ec55120b7a94e1c2e2416760abb079d83aec1af60ea7077d826246efa0e1c9161c24f410853cc384c48b24449c134c385e08ad8249873dc105e14e30e10021fe1187e4c30e1e260edb040585eac18d60ef90fc24ed0e1dfa2a5095a1c2aac1b563d4491a1c3d0c194a0ad296a1c362413260c25078f82bcc19293143840082d8413c20b809721c9e0c4539364385fc832124c87221106114e90e10020d890ff982b2c78873c3d05c04b10e737a0f5917ee8208c16b23043876e8810e157a085c9fc1c3bc41cca17849bc1c37f41b69278385658272c1016090b069582a6c737a0f589ac1c374415920c309cc1c250c10b9298386a0828226307080106c48a10415920b8104f88282275070c3b122e4aa0e1b161f8b04058342c3fb60ceb122e8325271073b0306c44a20e1b12088b06c582dac18620c9506e48294276070dc905648325475620a089e81cd92410452d038ff98382c1616080b048583c2c1a560a5b061d83a6c1eb2245d1501c21741dba0c229101c200467fa0d3105c882e0470071ff3070582c2c1016090b07858296c18760e9b122e8d84267fb0d8b17ee8202c1e0636509afec20041326179d0ffe8200c2f860a5b04ad82d6c1016090b078587fcc1e56084b167ecd904170134fd840185f0a49fb081906c888b741eb130fd857082e0241fb080907444fdf615960b4897bec22641909377d8414823224efb0c6b05358202c14160d2b064d8e6f416b1357d8400827c41de20b811b1087fcc18d2267c973ec352c7f22207c933ec202c1b622d1c953ecc6441e55327d875082e0244fb0d2d055f4f1f6129a0ade963ec2b2c1396080b0485834ac1c162bbc903ec352c1196080b068587fcc11562bbd85ac8cef610020999121082174663a0b8092dec220c10b939bd847e88572537b08fd057e886f61e163ebd874d821725d7b081905c04daf61a963f91191e4eaf610021fff05c883d041a822cbd843683732697b1feb05ad8e2f63f6a17b50411882f615ba0cbd042e4bcf62faa0b809b9ec8c84764217c3187c8d702667b2a5118ee8c8f27a7b0d4d046f4b4f61b120993119082d2448820d8b04258bf7410160f0b054187f6c16b62ba0991ec33f43efa085c9e1ec3d4416912c3d981e8f774185e0b37042b8a942607b0f37052b8a944145d2fdd86c58212c10160f0b0fed82d6c7cb923dd853183aca7bbb0ed5142e87ed448ba28c905f54a77610160aca98eec226c15360e9b04058242c1e160d8b04e582c2c6b8122dd87958c6441a612cdd85fe82a4a69bb0b5905698a3241a5528dd84058362c1a6120dd933c82b2a7ebb0dfd064f4bd761d06085106988362c1096080b07858226c3fb60b5b122e87f0c18460f3d10aec2bf410b93e5d922e8308a5cbb0ebb060b4d97618ee0e7104c48897450420b7a912ec3004123a0ee905f48321248bb0993047988f0250bb0a4d074183b546af13f9d857882e025f3b0c93062282a124f3b0f3505c04ee7645220a1c95cec29cc17a5339d85e482d22473b0a550782839125b3b0a59055a839824b3b0b89077d87fec633b2e1104644867616da0bd29f4ec5f7413360d9b04058282c3fb60e5b1bd848a761b120a69043482d22693b0b891c8083aec1df60da7060b82324580209ed050e49c7613261ffd040182f0a663b091907ac48c7612160f2a9e8ecc44418452d1d86a583c226a3b0e69148e494761c3a20a105e94a4761002261d048083c04193a0d9d16fa49876132638ed17768cfb46eda0803060182c74153a0bc31aa68296c12b6080b048583d2c16120f0907588ca3267db080106c482244192208d7070082c047a4a2df506a18be4466512eed84008362413261ffd1bb68224419220e0105808f4947e522df49c76c20041caa0d01044082274133a2e949bb6c200457e20b09078489eb41d623d251aa68350c6c520b81065082a841642381905718feb444da080b06d5891b43f71226d84c983b6c11261fd314b2491b613260aab0fed8236440db0a8305694feb61786095b04858ed424f5b080104c98e7344a5a3cad15ca88da415a6288d06518e6541a8208c1174682aac113608d91ee08aab61a720bc31156ce20413553cad84008362478d23fa915648f5245cd20b491062823641de20b8106ec83304488a3179042e82f0c4cf2089a9296c264c41f2222d071982f6460120aab0405839ac1db60aa506028224a445b0d8904c98ae544d9a080b056582aac1b56089b069d82d2411b2085d1ee083594165208a90541831e415a609bd04394e736749a2ccd15ca89b341016328d0581895324d9b099305b583b6c192a089305b28fdc2599b080104c9838cc4a9a080b07ad83b6c11260c05066e87e8c62f217b11aa68d8a466522d4d859082e026a9b3d0d1a72495361b120993056587f6c651a0b4905698347416522c889d26c20041b12358d1fd482d2415e20b29077889424771a080b0ff98ca3417020d1d06608b512771b0993076d8bb241e26089306198ae126b1b099315ca88da415a6288d06518ca345d1b080b05b58bb24192a0d651bbc4ca361b120acb06d58226c16923dc106b288d22511b0893076d8276c1bb6080b05058242c1596093b0475892a419293d0d84008264c1e0208811a0687ff410060a5305e18296c12b6080b04858336c1e960ddb05848e7a41e25340d84008217457e2089b064d82c2410160a0b0650827c416420edb05d582b6c74022ca896fac2004676a0e55137a8d39411d20ce90bc78b0d46c6a2d74937ac20041b120993054082244192208d70fc48217457e22c89044d82a6c1e12080b04858312c1db60c3b044982b4c199a3d1496bac2004132634e507b4823a419d2178f161a8d4d416ca3bb5163a8224c3fa60ad314648a59258eb0993076d8276c74f2080b0505836c43fb60eeb1bdac2b4c1906) (ReplayFast.packedGroup 6 0x85d18058c0cc113534db84008dd647ab60cdd044983b6c17b6356b04058342c13d6081b04da8348419693d5b9ea48e30a5ab7099305698a4cc1016089b193982174112637911ac04d96e3fb60c3b04058242c14b60edb054d8ac241845345b842e8fe4417d5385b84c98ce6c10ba0c9b054d8282c12160adb061d8378c6d35339b858183374570a091296cdc264c17d6081b04058342c3fb60bdb0569836cc1225369b9fb88244a4d371fd30fd14ea6e1a3a0cb4954dc250c1686209a914dc200410460a5b040587fcc12360b810710824324137366b05694fc6e3f6a20bd0bda4dc6e10021fb5170d83d0451ba089a918dc21741c860ad2968dc36441a620d8b0bc58202c1216089b0ff58b86e10021fb50bda8b2041e82085d0698832f45837084b147c8208a4837376b06f08bfac10160acb114e8afaa5fd70beb052d8a4cc59022f0a95f5c264c11363aeb0fda87fac1036090b06858256c17b6082307898224c1b6608bd19394ebae1002375907a0821741a62178b04258242c1e161feb05ad85ed4197a082297b5c5e2c5081376b84c98ab8c71c6089306118208c3fa60cdd18054d5ae1db60ddb04058242c11361fdb04ad8b9ae445608229b35c7f6c1876080b04858296c153636109e35c2d8c596239849a35c3004123a0d9304208b64c10c21fa10501839e415b217a511e94aeae18020b89048e8364c13da0c1d0636829b449560a7505e985fc417e20ea904e182104171a0b73045d825f410260cbb0573492ae1d12177b075d8fb4a6157091d0be88fb4c13860b8d06bc85fc416e60b7d040948cae13da0c1c9e95c23341802091d0616820b41a7a362b071487f041bea09349b15c364c1e6609a507b14a8ae10ba0e430411488ae13260b4304a182b4c6b02085c9c15c2e6410b9282b85c48ab2c11920cfb06fd83cec17760ea7050b83874143a2a8b06c94b72e18da0a3504164972e171209e712658b0426397091d06c983a4c19261fbd0791829cc18252acb860082aec2ef60e8904c482fc4650124cb85c482f9c2fce0ebb05dd8369c11f60a1d06d483a2276970c0105c4824741b262411075d831ec2ef60907047382f9c75460e8904c482fc41b5217f10754823c4143a082107538269c1e760cbb068383a1c3fce0c8705e9822e41db23d8b064982a4c107a0ce29ec5c364c17c60c73072c835e273172c8b05694a62e6e02098898c5c2e242f920c2904c48387459c2177a9d45c30843fe92a8b853682f3417a60a7306494b22e19060c229a45c5e0c1eb9248b859682dda71170e831fe98308c1bba2051052d4bc2e601608229b85c264c14460e230bff82c4c15e62b589e85c2bcc46c60c229a85cd0a417d5250b848e831f41cb1290b865d822ea62170ce306494842e1016090b044d8256c1846082307818e60a64172e7304eb4882e10023a7905848df4c17623f9c9c05c3d341d99280b8fd28e6ca601709931ef982b4c3fb60c3b04058242c1db60a9b1d7183c4a7be709930721836cc10ba30f307894a7ce71860e1907ac487ce14320b809f79c3874143a0a6d1a0849bce1326089b0fed8c1ca65e7080106c483cc4196209049a79c224c472609049c79cfa74132528f3876283c4a61e73e91044d483ce1b120d2918e44bdce199623f10785822f42fb60f1299b9c264c1a960f4b06658202c12160f0b044d8256c2fb63fb307894b9ce10020d890798822c412112a738441838e264e70993044d87f6c47652c738400836241e620cb105024a1ce1b462b929839cf6cc15a520739f90833ea7f670db305718cc24178527b384c987f4c19463ae305e148ece4d62085c9ed9c224c1e260da305718217273670b6d07594a6ce13260a5b076d8224c1e2608a306d983acc1a060bc29959c98cc161d22b386c482b2c18d63f8305a4492ce1b260cc7060b8874c14a920b3879d83d1c14a92f3385e98379414a92733960883d1a7667099305658372c10160f0b052d83b6c1c762e4904114a4ce5da609929899c2e24692208c907728cc445145263384c98a0cc1d0608a506118296c10160dab0fed8a64a70671fdb05694a0ce1d063fd29819c99e4104520339cc987f6a7fa70c231156828e26fa70d89076d8e9e4101609b11fbe48f4e13860bd29ee9c33ec1bf60f3b05dd83a9c142e31d39dce8364a43a717a505e94fb4e2fa2259c9769c296c1db60c230fe98224a55a70a5b06114cb4e182e22d390ce8938279a70d89063282a5443262f1305a44a34e17120b3b055d83cec1d760f4712708ed4e14520a5495a9c264c1a560f2b04558202c12160d0b0fed8256c17b6082306118224c1e260db31fb84e94e14e20e290748825441ca20b0f04fb82c9478020e8304d58e20418453f938558839c43fee0ec505d18ae4e11260d0511c9c276c1416086a96c9c300410c21fa106bc4e64e10161faa94c9c2b4c1e863e2090c9c264c15a2086905dc836ac1756080b05058222c1b160a5b041d838c418463981056982a0c19060a509789c264c15960dcb040583c2c14b60e3b06118e6041a060ad305418320c13ee0b0f06a8832e25c270993064a88d0c2f713a13860083a2413120bf11b004f04e17520b8906c9826a41bca0e8906bd85dec1e760ebb0ff38369c17a60a6d060e4cf8e13260f5304698235c1b6e271d06df8256c71c6090b06f085f543fd61fb49371c207c60793ae3845e8217255c70801076d8376c17b6080b04858342c4b4538e384008296c12b60b5b04058242c1e161ff3056587fac109621a291b1c264c14b6095b04058242c3fb60ddb13c882b4a42c70f2104984f98e453a09309731c7fcc1616080b078582fac14b60e9b04da8308c15ba085c9231c2b7c129a1faf076285efc157e080105d18224c1db60ddb05ed8202c12160d0b060f8968e3fe60acb0bc58206c43470b81151088a746d4717b50450824c2754729211551c338c61c132a385c4890441d76177b0744836a4135228a3850e8295441470ba705dd82b1a5e470dc50562825ba4e470d8905658ad0c15a20b489191c30041712))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9890744829c41ce2082904b8821041c3a24e10ff883a9c1d760f3b04bd8239c17ce3417067d83a1c128e0a9313db85ef4536e0ed305f24b93e17120cc7056383aec1776177b05d38a62a789f0c011dc7890444b960ebb063d85dec47ee0989185b85e04505608f09dc7c2e243f920a291e6148e3e17120d930464890444b960cfb1a4883aec19260f3b0bbd8329c1d4e0989070e82ccc179a0aec9e47c2e24561e0ebb162b820a41cda098905bd823ec19760bbb07b385f9c62152b0f8bbd8239c17ce0989141b8324a6a1f0b8917fb8883c11920cfb057d83cec19760d7b073d8311c1d12094504044883e17120dc30fe4826243ef608fb04dd82eec12ce17e7166e4bfde1b860a5506638efde1d760e6705f38b37247ef0c01048e8364c1576177b047382f9c682e084104c48324c18ba0f331ecb4ebde100208231b9d8256c17023143048583664652138f785c48addc1d76177b0744826a41b520a5510518307256ef0b8906638369c14aa0ba9060e4d5de1576177b07448e84c2fe20eae90bbccaec62853e7785c48bb847f6e0ebb0bbd8ab2c1d1209a9052a8231c158e0cbb05dd82a9c174e0aed060e4fede1b260cc7060b8bcca4f6f091d11db8324c18ba0ce291dbc2e24682e3697075d8262410522c5694dbc300413120e891acb8e2dc3f420978935bc2e2416f6177b065d83aec190e0da7065c830a4183938b7860082184101130b785c482624110a0c9304f383cec16760cfb1d0982322466f0c6d11954f4de18020b8907a38231c198e0f3b065d83aec16760cfb07b385dec17ce098907448324c7b2e084105f8823241ce2283784b88338a606f09891beb83a227faf3a130738823226faf0b891d8b89c0277af3de7056f4af5e134a365c99ebcf95c7bad23d78fff821fa7baf09931a6b8217411360c9b04058282c14b60adb0411836cc45ad26d7847f8f79c187d2ad785b7833bc7bcd22d786f18cc5c198a31169a6bc22f4137a0823052d8256c1016090b0ff983cac1cae215706bf4ad5e1002261718a182b141a620d59049882d0474861791078c4855e1b8a26169f2bc284c2f7e3f17072b82b7c662e08bd075e8a0ec76752c5786c98331c1b4e0c17052a8fb8418392057840087f843f6a0ac107ac49e5e1002314304628d902672f179705088be827b2f0b7106b88338a6b2f0c0105c48232410120a71073d8a42c10812e9795108dc6a6d2f091d06bd823ec1e760bbb0bd385f9c502d2c97848e82cec1b760f3b05dd8279c18ce28169f8bc2c2c6e760f0b045e8faf2762f17f1053882322662f0993042e8945c11360db318194945e10ba09e316c28326a622f0ee30bdf8b05a7c2f0cd104688330a6c2f31431a804985e62860b589d0bcfc1c2f092a17866283b14186e3901041b4b05e67ce09929a0bc247410ce0be7140bc3d741526083d06494ff9e1eba0f3b0bd34df9e1e760d7a93f3c30441cd20e0895f3c3534166d33e799a382e4c45b53de7840083624630e0f11044882a4411ae0e01058083b5c15e63967068e8f59c18460e5b04ad8282c12160eeb070d87fac1bb60dc504c98bb6c1e260893041983af415460ef51a544f59e14223b7b1a7d8b06c1461396797d38308c14b6095b04058242c13d6091b044d87fac1bb6085d06e28264c6eb233470789826d41b660bb30686832d25f4f35a7042e8226c10160d8b052d838c4104609151c934d69e15ba0cdd10538f29c1c620915044983b6c17b6080b0685827ac10360cb504da4f29e1b16178b04058242c13d61feb1d4d826d2414f09931ab58244c112609150662838c467360d8b05a182ecc1016091b06864e49e5266300a9493c200418160b0b17318282c1e160d2106f583a6c7536085c9113c264c3fe60e0b1b9d8202c121608bd072183b6c1876369a97e3c20041326356b1ba38250c166a283b1b9d8208c2f6a09b5052d8396c460e268704a08202c14160b81050d8246c17361fdb049d8248410ea3bdb05de8c76c12ea0ad30709820541265374790a38981c168623471c614cd1e6cb62d5a91a3c264c3fe60e0b195d8202c12163bbb18a3c30ec15a521479bc382d0c748e224710238caea748f3d1d0bda8acec68b52247840083cd41c1a0b8110238bf746af20f4105184811e70b63b7b06628b56a6f0f0801141d8dcec10461fb50bda8296c1e6a080b05c08226c3faa085c98c3c31fc650d2187840088a7471c60f41069849a1e100209b504a088a6a650f0d7f05798ceec57f63087061d8242c1c1638c29843cbc1c6c0d208787628c76a7e0f0e6505a44bc1e13262607045e8390c15a61fd317fd48c1e10020b3504a18a0ec104609b5052d825041016229b050d888826c0f3a071303cdcec71853a0784c98a01c10ba089b040583b6c4f75340784c987f4c14660dcc9403c2c0c19ba0ad306d98bfee12260edb040587fcc71852bfb959d8edec4af636fb042e8226c10160a5b07ad83b6c1046293b06e28a4ca6df709931a7d8a0ec104617b5072d8256c1d7a223a9a7dc264c197a08bd072185ed415a6081b0fe98342c17b609129dbdc7f6c1876080b048582fac14b60a9b1c5e495ee1326327b0bda82fac1036283b04058342c11360bdb1b5d8217264f70801143d822d4197a283b1b9d8bcf43f69287b842e8226c10160a5b076d8208c4f772bbb1dddcd4ec13252bbb86e28c02a677732bb06118296c12b6080b048582b2c11361feb1c6188a745c3638e29b5dc390c117a0ad305518244a65771ff307058202c12160a5b1f9d492ee54420de107058e38c12163f3b9d418308a5e773abd05284dcee3fe6263b07054ecee718617b4959dc2c0c15ba0cdd0fda8b66c5075353b85c98a4cc198a385a949dc264c15a6300b06d983b143f460912931dc202c12160a5b061d89f6a44770a0b04858236c1bb60913147989a6a50770beb0ff58202c12161fdb04ad89f6e48ba08229dedc200413260b3504da8250417020e21049082c3417660bbc98edc2bcc6db636291c614bb6e61922f0a9b6dc264c6cb62d5b05c98d36c45b7) (ReplayFast.packedGroup 6 0x388b06a75138699420d9325b082db417a609b304f2839cc668e0d1d045b8cf5c613e3de707898a4cc1bb6356b04058242cba414b6187148b15c1d2217d3184f834746eb2334714d98202c1436696106a682cdc7bce08deb4b0c20041b121fff07818308cc7420e5b0548831d41416356b070d83c6c112609f504d187eb2d4c31fff043b83c7c2ffe09ff05af8e73c2f1a30feb630c2e24123a0dc305b6830a4e54222c3079c561861b2655a1054f99e8416da0e6d05e98267c13663d0b068183a0ce5420b4eb3d0c38a458ae0e9131d08340c1d6608a32ed08224ac7430c23057a9f68652f20e5aaed0c2f6c1a16081b04da8227aab430d6d044f838a458ae09b505fa85f4c5016283b04518b66a8343080106009ca841c520e910728821041442229d05c0834c414820e4115c95ca8617120d9305b6830a417a60cb904f283b6299430db71ef382f7aa943091d045182e8c1b460eb3040f8340c145a0c2316588296c1eba080b059e8d9429e430edb06ed82f6c1016090b068587fcc1136095b040d8308c10460bef3e90ca8847e355d219a1f8226c3fb6095b1e1083a5aca431fff057f83bfc136e091f062f82dfc19f20d930fff9a0841db60ddb04058242c1136095b06118208ce8420d1d07818220c668e0d3f04e7826cc1aa20bd30676838a2e8430d930fff8c27c7b8217d310f082cbad043089307898368c67ad5021876d8376c1016090b0565823acd1814fc18bc68e73c47ad57c186a883db41c5147c186c482e243ffe0ab10538839c4105209710be496d0415fe0eff07ab826dc171e091f062f82dfc13fe0c6f04df83b1417460893076d8276c1bb6080b05058242c159617ab068d8226c3fb6086b058d83c6c11d6095b05a49230411f244c1079287ffc1c9a086d1c0551306120a09f907329a306453a0c94a460c7ffcde8208f906118dd646b020f03165e5bd063ffe085d06ef823e41846082310438d3eab6830801117f96104c8820ec534c090904f2825041072a82d54133e0ba30449886441399794184c987ffc14460923069185e4c177e089304ed8376c1416090b043582c6c1e36095b0482827341d9a0c15043682dd43eea0c22a120c36fc1746089306ed8242c12b60cf9138e591061cde0a6f06d794102b083080107b482ba47f26088ea820cf1f4141a7f0106a696e041c2a0ec504d7820dc10de0baf04cb8c61ab7034e8134c09360419f2309f045b8cf5c2fa63de7166f8b15a9b030d8904c9830941c4a081f04d782e8c69e5698186c48264c195a0aad075f821bc1746089310c883b329d030d8904c983474e5020cad055683afc1dbe0bd517f45ca0619f237593840822dc1b1209931ef3838941b2e081f04d78a1cc5c620b1918c08d42c5441708185d78237c1b460f031dac5fc061802091d06c98b93c53860e1d12708295410820ea704d383aec739e0f3b065d825ec10ce08e7077389c041d120d0707438251c2f8e0c270ff38321c104e09171c5b87e8418c242010bdf9300411ba0f5d04718dc8417ca0bd30761825e41d1a0ad91d48829d284030e1506628a85c1ade2ad6a600c307c123a08f916ff822dc7bce0c5d300085e5c10260ad91fbf58006123a36a106c983b6414f209e5074682f4c14ea2cb105c1830325bff091d06c983d7411c60b3d1b908217417a6089b0be98a02c1016300b06818dd9245ff0877078f85ffc149e0b5f187f8a3fe129a0c3e987fc33e44dad20ff954d8264a7eff29bf120883aec15760c7b0bbd82624151e297f1cbf8ca8c471e26d69cbfcf13c4dad297f85c48284c7bce307f1d3f823245596285e9d3fc364c19f60dfb079d82eec1d4e0a17050e838741dda23e0983fc2e241b2632a30464833ec1bf60f3b05dd83a9c142e0a1d077682f4c2fa6375f184f4a6fe17120f4918c58ee3c5c9e29c3052a8e73c13120ab10738820a41c3a24e104d383aec19760be706438dcfc759e3bd69b9fc3004123a0ee9040783ce4158a0df7059287fa4447e0e4f06498228c160a1fab04358202c14161ff305958c50c1eb1223f960b8ad4c6c5236169a1fc364c55be0d4d1a6f89b5c11be0ebb06638369c182e3ddf05e985f4c1b8a309e9eefc2e2413660eed060e828a41cda0a55066f82b9455ae0cc5184f8320c7a152adf85c48cd7c11920efb166fc3aec69bf0d4d136b8237c6ebe0f13184f8376c190626429bafc33141d8a2ad71c8082eba66bf092906a689b5c11be3a5f0be98c27c198a0ec5156b82ebc6aee0ce506d28f78274bf3e77054a8fe7c1d760abb063d85dec55960989142fce84c11e20c4112314fe7e1b12099306c98305c1e2e349f05e985eb42fda09b305b98290c10460a5b072d8202c14160acb050d87f6c1c360b49063a82b4c3f220c83077a4d27e1b260da7060b8d3841839309f976d8b05a413f0c0105c4824741b860f49100f827a417d21f81052e8397457ae350f11078f23c1a1e0b6d152885fdc11ca321f060e8efdc1b4d321f844683c3412f20e8706c383cec1d760d7b04bd883f2403f0c0105c4824741b2623af06bd82dec2ef608fb1b4b83cec19760ebb05dd82cf418ba087b074382e1c2f8e0c270ff38301c3f0e0f6706638369c2fce085d064982a4c11360c7d0bde821f410160a5b06118208c1a060d4d05a6829d474de0c1d05c68d1bc14520b6d0bc08295417a609e50fe84e9be1b260eed044682f4c12f217d317e74d1be17120d93060e828a410520e6d05b6829544d6e0ce305e98226415ca364291d7c2e2413120e89053887f241052080106008f4bc1d760abb13808d05c10820b3d05108217411360a9b074d8202c12160f0b06c5834ac17d609cb058582e04453a232f13cb82dba465f229d174b4f4be18020d93077d8361c168e0cc706d38b15c14aa0c1d076985f4c111a0f0d1be7821046b2e2c97047282cf410ba089b04058296c10462fcf98bc838ba6f9f0c010ff88218412f20be499e7c300416760a7b042087fc4536e0be49ce7c364c1af6177b102083cec1d760d730ff388b4a759f0c0105c4824741b26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x314305c0828641eb15b29a4a888f5c11f25d28b994cb93ccfa20a5505388e73c13115d2986008364cd49217810538826241af60b7b0bbd823ec1e760cbb075d82eec10f60e07068383a1c128e17c7061385e9c3fce0bfb0fc38245c198e0da70bf382954739e178d29a497f2417a60b6d071483a4412a20e512414839fcfb91482986c48264c195a0ead071f9d144159d5fc9848e8364c1da6443105f1835cc12e609e5162b82a4c1ada087d053a82d343fa20b8cbee4c24741b260bd30be982db4183a0e290748825441ca20ad9376483d74efe20c6333988367c1cae76c8b764c218c52420eb2bb64c2cf4efe20c63053198224116e68c904c9822341e1a0f4f0fd78237cee920e830ff482c946cd608e5155682b4c1e86082eb464d82243f5e088d078682b14ee921fe304728827c1c327308bba4c247417ca097906be8942c15255b49848e87f8c15260c7d06a254d2610020c0106c983da411d20ce9050783a3c2f1e0c4f20a482f4c16da0e291d2985f043fee0a63074250526123a0d930769910c413ca2c57062e88c8c17ee0d6d1959827dad4930b8906c999f442f1a7b3139c483b4c88620be31e9b8f23c14aa0e7105728279413120d7b05bd85dec1e760cbb075d8341c170e0c07064387e1c1ace2c57076c82fe418520d6d35888bdf2e7134cb1059e999c4bb127d898627941c2bb1317bf040083624e3120e8104a48235c15ae498906a68215a931333fd19cb5c6261cfe0c0105c48364cda1227010ff187fc41d760841058382a1c198e0c17059d8295417a60f3b047282db41af60807076c826241ce209710be48353419320f3933988367cc11208b7278458226103e1fef05f78353c1422285ca784cf4bc3f5e0e1905629cc24105e0f4f136092c2662862d3cb984c9b8c17aa597105708ede4587a08ceb684c264cfbe262090bce8234c1b6e0b1d138e83bbc14de0a5b072d8256c16b60f452f04c202c1416090b078587fcc15960a2b07958212cd413229d15ab8c50c1b3235fcb104c22dc9fe209ef06b7826bc1e8a7af105109d5c417de080106a687fbc9de20a11040587fcc11360b81042e8375476f14ff186cf95fc2efe33761048e55fc6c7e273f0b3f8c364ccea20bd304b887f9c6fce0988b9f8d47c414427af0b1f8c2314158a0eaebef8c364c1ce2098906bd82dec1e760cbb05c387f9c3f0e0bf905e98298c150951f1a578826241ce21faf3ab8965c415bd4ef186958296c1eb20c2322b88e30af5e30c01042088fa410114af186008364c1af60b7b0bbd823ec1e760cbb075d82eec16760d0707438251c19ce1fe706038321c198e0da70bf38210417a60a55051087e8416da0c1d18e5835341e1a0a6306998df3c19320ad9055c83a441b3e1faf3f389d5c610020e19050c8c2028ae30f0310de82c2ab2e3080105088b40c4f060f5905c08a784465d7e71851f82b7c67fa0a1113c188a741a61667186008364c1d120d7b0bbd83cec1d760b3b0bdd8251c3fce0cc706d38210417a60a5505b683074156a088d07308b67418b20be4a838c200413260d9307b4823a419d20ae9054b82f5c141e0e8f0bc7824049d620c0f3958833c41d120d7b0bbd83cec1d761fe7066382f4c14aa17d306328231412b20d2b07958202c12160c6b0fed8256c7a061f84a758c9c041d760b0705438331c14aa08e5076c8f34c17ed72b186c48231412b20d2b040582b2c18d63a16a658c3004123a0dc33258c3d742f4e1fa7063383cec19760bbb06bd8299c13ce0ae706dd83a2410821ff106098b372ce63179d19f182f7af663091d062e910c4faa2086305b69f0c414aa4e3106498da5c682e09e7074483aec1e760efb05838361c168e0da7068b8307450160f0d05c182b64679d4e31a4688a4841d660e17048b8345c1e760cbb075d833ec19ce0b7b181b8304af86308c70663832ec1d76091705f38a4845015443185c48364c1da623b70739829cc14aa0cc7056383aec1776177b05d38262410520c1cb3e8c30041712091d06c98c62c5c9e29c3052a82104739e09890744839c4105209710fd087fc449c20e1d075d83a9c134e0a0704338239c1dce0f3b065d8341c1d0e094706439ab4418ba341707398304ad5a3091d06c983d7461c20c991551834cc15720ed3056c8df3c14fa3aceb268c264c1c16373b048582d0c628d48d186008279c2fce0f3b05dd82cec19ce08fb042083a243fe20c12b3a8c24741b260bd33ea887f9c182e0c5d079d83aec16ce2aa2bea8c364c17a60817060b832ec1d760ae713808304c682d595185428be7417f14951a3e0826241af60b7b0bbd83cec19760ebb059d8341c170e17a70ff382fec190e1f8707938359c122e0cc7052a8319488a20dc505279a982e8a30e8306119f6841de94451864787ffcd4c27d11057f83bfc1eae09b7048f8317c16fe08f927e0836241b261fff3290831bc91220bd30be98c27c76660d1d1bac82d24668e61913b88823b419da0b330597826fc1a7e0e8504d183c0c2fd238f2b0c8c200418021fff07148a6cc1d22080b0ff982aac14366961069f8354412a209cf042088a7411060a2106118bf7417020e5b07188346414160ad104d5833641c7148918fff826cc15ca09e519a382bbc165e0ee30fcc8c30aee230d9304f28239417a60bf9059982a12d623091d06c98370c19720f39045988b0afa2339cf0bc6823e410027111072a825541aaa09ef0bcf8297c1abe5860b888c264cf0220a2306918354c16a60ad70bdb85e4c6e160893068183b6c13b60ddb04058282c12161ff30565825ac2f1654110741835341e7d541186e790684154a5020bc08d20442f7e44e0b408ce2f41845481186c48264c184a092506cb828dc1a3e7ae107148b15c1d2261e10ff782fd41aa20bef07598353c11460893076d8276c1bb60bdb04058282c12160d0b0ff98226c1356095b040d8a884717a0938b0f0d3c84112608a32a5083acc135e0e850bf482ce450660d4ebd70c364c16da0d6d05e987fbc15ca09e52790835bc1db20893078983b8cd8c2) (ReplayFast.packedGroup 6 0xb5f047f830fcba8a5f19187f5751617126f8525228232419f60afb077d827ec1bf60f3b065d83aec13760bbb06bd83d1c130e0abb07838285c13120e89052a82dc411f2346b11985291655960ebb06c387f1c1c4e0da7060b83c5c19f20d931198827b457560c1d05b8831b414da0989053a82f4c1af60f3b06738c2aadf0b0b89054a8f04c18020b89048e8364c11920cfb077d837ec1e760ebb05dd835ec1d4e0e17055d8219c142e098905b88210414420cf911988a94413ca0bd3050688a0414da0cbf1e35923a4167a0f5cb342c2bccf5f217bf060f8323c1b3e0cf9060082e24bc0a08c9067d82bec1df609fb06fd83cec19760ebb04dd82eec1af60f4707538385c130e0abb043383c1c142e0989074482dc418fe0e7f04208288445020adf072b822dc147e0a0d288282a54123a0d931da1923a41c5e0b3d04f283d7417a60a6d1e355441614aa346b1da1838bafc0b2a9104ad5781612522acb075d8369c466e7cf9069282a5418fe0e7f26fc8276449660ea50bd2826cc693e17ad056f8264c1cae08b7051f87ebcd7f20c2307818320c15a61fdb061d838ec1016090b07858362c1c160dcb114e8a88447420d30b5fcc264c14b60e5b04058282c3fb6093b05698320cee314df986c482b7c199e0e57045b828fc1d060c2317ee8caec14b60e5b04058282c15960aab04d582d2418a209391ae083362f5f308f92f8c8367cd5314af984008985c62860d99167e50be61c9a0cbebe7ccf9dc14da38f6b67cc2e241e920cc922cc823cc19e60af3050a834541e2a089525cc88f5caaf20877078f85ffc17fe0a4f076b82d7c11fe0c3f1943975e4771e2e4f052a8e73c131209712f8c575e6be32097107369e26413115579a7cc9b56491b25bb9283c979e482f24e79056b9a2e43fbd4179854b9a2e4121d5e7985cb9a2e4113d4e7984c9971e4175e0bef076f85e5c15a61fdb061d8202c12160d2b070582a6c87315c79840083624132668b907888224412920d49056987f6c10160d8b0718541e61002098106c085edc670208370fed830ec1016090b0fd582a6cbd715bb98738826241af60b7b0bbd823ecc5720f3b065d83aec1776087b068382e1c2f8e0c270ff38301c3f0e0d6707b38331c1b4e17e72d1c57ae61712091d16398cbcc11460ddd042e82cf41eba62b904c4829c43f927b30b15cc35ec16f6177b047d83cec19760ebb05dd87f9c122e0da70bf3960e2d1736fd904c4835ec16f6177b047d83cec19760ebb05dd821ec1a0e0b870be38309c3fce0c070fc38359c1ece091706638369c2fce58390451968e41cfe17bf371c87ebc92720c1f122e524e63fb60c3b04058242c1a560e0b054d9a362dc73080104c983da415d20a0f0ffb941641c095a3986008364c1b8609a505318258c14aa2c5705e9835b42fda77112fe48210c1db217811a37560e6123a0d933bf88324c1eba6059149091c6450160bd2b7ecc2e24123a0ab10538839c410521fc93d9883d74167a17bf060f8300413260d93073f82b4c3fb6083b061d8202c1416090b069587eac14b60c5b070582a6c3f5e44d904518c384efe20ebb04f382d1c198e0d17162b83cec14aa0ed3075982cec89d20d030420828342f861ff1066183ae417c944d9840082c141ed268d986cf9de6291b309930bce87e743ffa080307a98234c11ae0db705ef85f0c14b60b5b040583c2c3fe6084b06a682cfc54420d31049882e4474856d59860082e241b2617a70fd38219c18ce0f3b065d83aec17760d7b04038221c1e8e0ea704f38261c1a8e0ae70583836ec13120e890538839c410521fc90be482104f6620c1d162b829543fe21fa106b98c72c1a660f0d1be782b6419320ab8a82cc80cc15a5605985c48364c14521fa515ce830729f333b8f39945de66100229f31c618217416b20f590bcc887ca97331fff0bc695664129a0ddea1ccd5ca44c2e31430bcc83d641c32085caacccee3ce65228fea2ccc2e241b267c990fe4828a43f4a098906bd85dec1e760ebb0ff38369c17a61fff2d4c821fa8d330d3d061e83a4ab5330eed060e5aa66191e17bf056f8307c1cfe08b71ef35f266b652671911eb97c6412e20e6d04c48f30cf1330d7b05bd83cec1976092705fd83b1c1e4e0f671e9557c661afe0adf049682afaee330ea3049955c661af60e88b38cdcc6447ad471986c985dec6d2e0ebb07398b782e6330c01048e8364ce652178d3ef485e0414e2098906bd82dec2ef608fb079d832ec1d760bbb043d8381c1a0e0e8704a385f1c184e17a70ff382fec3f0e091706638369c2fce0a552fe482f4c16da6ec90714830741eba0e9104a883944167a08f9056c920a4a69208b706cf822341e1a7749047292fa42f2e0bdf0fef82fbc11be0f4f04178e00c96114be9873f8307c18fe0e5718a8838bafbd30d933d98953a41da6443105f18f4dc791e0a550738827941ae6098906bd82dec2ef608fb079d832ec1d760bbb068382e1c3fce0c07064387e1c1ace0f6706d38b15c2fce0ed92ca8835b4d8c236911a37553a6cf520cf92874513a6123a0e8933388ff9c1af548e99c018a88490d150e98600824741b8664b1059e999c4fb1273a93bf88298c1b3e76690fef83b7c116e0bdf05f7835342f2e796918a182c2c65760f0b074d821741e0608debcb4c362411be0baf19fe82b14dcd20a213234820bc46423f40b734c880ceae22e42bb34c28441a9a0a0d045b831fc183e0a3f0bdf839fc67fa339718a8838bcc8d20a2128348880c10d23620b234c300410827af1059d8239441654869840082e04a0d333fd05c88880c14620869114e83744ef530ecb05058262acf530d9305e999fc4182e7df1075d89c02e7530c0105c48279c1bce0be70bf383cec19760ebb05dd82cec19f60d0707438251c180e0c870663823ec10820a5504c4828843fe20e710be482f941d8633cf056c8326411f20ab906818308c14b6095b05ad8202c12160f0b0ff98226c1e56084b31f8822dc1b3e7d8919cb8200462860b812b948cc741cde0a6f042e55ca61002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b062d8372c1a6209310fda87e4411ea0b490be183b4448820cc2b6bac5efcaae94d7586bd837ecbfa95575847c822dcd2ea0c1f2daa8e30ad2eb080104c996cd4d06a483523da96d54f2aa1fb50bda83b541baa4eb505c08202c116a0aa104508312c17960a5b042e8308c10460c9b054d8320c11ea1f7505058242ca66a082b04e585ecc3f667f5506c482454102a0aa905a482f24138a0ac5043851ed610020d8904c982894124a084904298394ccd6a1fb50bda837549d6a080b052d8308c10463f1b065e8326c1d360a0b078582eac18b60b0b06618eda417014eb5840087fcc11365bd4b35ac20043ffe0beb0bf587fac1836080b05058242c1e160a1b068d8226c14560e1b058d83c6c11b6095b0655831d410ba0c23041183a0c157a0b5906ac83714158a17a3078c8375411827135340a56cd611e60cf32c9a8307ca66b080104c982b4cb6aa1fdb061d8202c12160beb054d87ed4f7aa17b4ac9ac34741e0609d5309a5c4d61e9a09cd0fd6584d6100268350fda8225417d61feb04058242c3fe6085b0bc58256c1a6209310be182e447c2e0b80a11ac2fac3fd6081b04058242c1a16089b04ad82f6c10ba3ac904115a0d613aa3b78a41addd5417d6210b0ff5580d65cba2c00a01ac33e4182269a4afeac3cb4e0a96fd5858483c2410020d8904d882ec443917bd586ea96f5610ba08b505c052f5610020cf92daa8a884cbaa7955276a87ed42f6a0dd52aeac2284170165d5844a891743fb60e3b040583c2c1b160beb06e5834c42f6a1f9105c8891829dab58d5114e82b2c1396080b048582fac14b60a9b34085cb561a9a0d76a96ac225448ba1fdb061d8202c12160d8b07058a884126164d585799ae54db2a2c16ac6ad0954126168d5b26882c0c657570d5840087ed42f6a1fd513ce5fd569aaa38c304ea92d529eab6b9525aa5dd5610021fb50bda827541baa7654adaaccaec19065354a5aadb654bfca085ca9aac264c1c1638031b9d8242c1c863146a6aac7ed4136a38c31c01832f46e75795584c982fac3fd6283b04058242c11361fdb04ad8308c1e060c83118d5d9561e6a6654ab2adb3e4e3896655859a8c2028cab0b35042e5e9561326085d065e8390c6f6a0db4a92ac320cbf4a0ad2a12ac362c2f16084b17ee8202c12160f0b044d8d2f288ab0993068e8337419860db306895c156c0ca0988a82ac202c3fb6245ca02ac220c18323fd2afcac362c2f16084b04058242c1e16089b079582d6c58856b95a1ca8308c6af2095b05ee89e12872b0add076e8caa43f696d95aaca832f4157a25e0aacac208c5076095b0bda8242c1b7a3290a4cac308c7a3a0a5b04ad8202c1216089b0795821741b7a0b58ab4ac3874cd2b5aa5050e51a5613260abd0721822f416b20d2b04558202c1a161fdb05ed82b4c992b1fd306895d2562f7e0e57045b839fcbe29789586b1831b41ee23b61061a8f212a12b080105ac83d641b322ebcaf8addc54de2b0a5b3e0a88142ee2b0c23238a8307cca29471584008217411360e9b040583c2c1b160d2b058582d641eb208190fec82e041e420a30b28ac264c18460823054182af41c8634dcb88ac2174f82a0c23041182a0cbc2b0d8904c9821741c860abd05ac834ac1e56080b048587f6c11d60ad306128289419297c1584008296c12b6080b048587fcc1e560b5907ac85e645d796815840082b0416820cf4a80ac3534f14a73e4a00ac220c18323a10aff2c200411360e9b040583c2c1a560beb058582d64d7cb17b5102b8c9f2e7cb2281255283a9c1d760f3b05f387f9c15260e93048e8364c1cc60c6307ae82f8c17a549e5863182f4ae3cb0a5b04ad8202c1216089b07959de62ddcb0c2304118320c41fd56e5a5728295417120d930fd2828a44a394ae586c983d1c158e0f3b05dd87f9c174e0bd305b683872e9cb08f907088208c6e7648e4bc72c2c545de220dd04115239612b659652632543961b260e6d070e83a9c134e0f3b065d87f9c122e0bd30fd28318cdd9230e0b5b2ccb4c1b254b65869583cac1156080b04858342c2f560c6b04758232cb34a0c95050487fe41df15965918e9d992d2cb0acb04e58202c12160d2b070582a6cbccb52253732c2d6470567665840082d64663a6724a332c2b2cdb4a080b07818ab4a94cb506504c45c996453a4af8a932c5f3c1ede0af904a783a0c42ee2f5ca632c296c12b6080b048587fcc11360f2b1c618217417320b58a832cff5c1711606585c48ab2c12e208c8afd2c212c67fa0f0b072182d6c104567a586c98e404693a0e71075d8f30c182e219ca9d2c20044c2e314310b182162bb4b0d4d1ee95b696159609cb04058242c14b60a9b15155e6961cd20a08acd2c2594108969a584eb98694fd4a0d153a52586961c12091506845fa961a960f4b04658202c12160d0b044d8256c10366810ad52c2e249e4a0d92a552c2e241b260efb06d38305c49c20a1d0536839b4ae4974a5844a891743fb626e919055e29617120d930bd38219c1e760ebb075383bec182e24e1050e93c961ada096d2b92cd3841191672586cc82e028e4b08010ff9838ac3fb60b81122e85ec41e122f3505a583d2c11962e7d05058242c1a160b1b0fcd8236c12b608ab05ac85ec410020a01050c8cc7415820819042c82af4178608231a0385e8c1306177506e65c8962f32085ca912c200411c20be105c05f096123a0d930ff185f8c1eba086305e9590961b120bef069b83b7c2f2e0b48a412c2e244b962411075d82aec18f6177b0773826241d12282b34628300417120d931e279a714742617f106d4823c4143a0bc104d3832ec1c8e59c5076983cccefe20c12ace2ced2c10c969c585c48e9fc119171c585c495d142f1a2411075d82aec18f6177b04c483a2451fe0af32e629f314559608c9067d83cec1e8e3a7f052a5f31611f278c4ae62c2e24152a09a90464825341c9a3491046f5e316171270c53462c295465462732b862c2e24be32094d04878227c1a6e17971d3f8a17c11915745b342821dc1e3e17ff05ff8293c1dae) (ReplayFast.packedGroup 6 0x98b0bc48d60aacbb080106c49c234f33a545d078482c2413620bb1323682e046c421ff3059483ca410162882aa2ec352c1196080b068587fcc11564398a42ec264ca01a525517ee5817610020d8906c58352c1a620931078482c2415920d41059082ca46c416b9d86a583d2c1016090b056585e2ca0197d9d852d82d6c10160f0b042595c32ab3b0c4d04e88f1441261799d8ff483d645e6a2783069582ec41016506d0ff99bf52bd3b646d05c05ba76802a6f14a74ed0c74c63a20732fea59a7615760ebb2e068904413ca28d2a54ec296c12b6080b048587fcc11360f2b29128aef2993b0ce5057282e24863a631d28728f042b13b0a5b04ad8202c12161ff3347658276b6da476ca04ec2e241b266b0d052a82e942f4a08c905e982fb4138617a905b9835e45b260a451ec558c767de60d92a18ec2e243fce0a17079d82eec1d4e0dfb050e9bab41c39791d86ab838fc149a6d74a48ed07347201711d84e282ddaa23b0f3b065d8309c2f4e082704c6820341d86348aab0ec3c2c12863ebca30edcb3417117a1d8bda9c3548ca96a1d8600824741b824699069a58876123a099306c9825b4b54a0bd304d98cac415a60f5d0541823744985681d94908da4461c1701d86c487fcc1816080b05058312c1a56094b05ac83d6448420a9904cc837c4eae2178906385cfb61002089b074d8202c1e160d2b058588d429bdb087704568275aabdb0801076d82f6ce3da080b068590db4170171ed876d82f6c10160d0b044d822acb1da085ca776d9bb41616362910de59bb63fe60b0b040583c2c14b60edb074d83c4c112627b3066e8f522b9db0801040c83064610174ed878c8347410b164ed875c8d47289db0eed04e183632b1db179905ac5a3b615960f4b0795952b2a1db0895122e87f6c1876080b04858352c1a560e0b3bfa59db63f1a6ee4a3b6cb9f458fa27b8adb6c226c1536080b04858352c139627b8a1b6c226c1156081b04008cc741eb20b59042e82b041b7a0bb4acb6c293483e9696d85c4838747ba66ccca8b6c20041b12506d078482c241b62357d323691c9417023621040582c2c1e520d2b05b58296c1e160c9507ac83a6c2fb208a5060c978541785646d84008362419420af105ac82d2453ba0d2aa836c20041a9608cb04058342c3fe6089b045582e041eb20b59060c9c892b75b0e7d075a5aeb6132669ad38468224c7b660ea3056989bcc18760e3b04058242c1e160d4b07058372cdfa969ad876d85f6c6fa6080b078587ea43fe60ccb11055bab61cda2e40a756cc50cc65976ad8ff982c2c10160f0b069583a6c1eb20b59070c8e0aaa55b0dfb1ee982eec142e2c00ae56c299415322e1313915d2b61cae60acaa56cbbc4efe964adaf16908b2895b0b8906c983bec1b4e3c4104d6836b43fd960adaf8c958b41db60ddb05ed8202c12160d0b0ff98226c12b6081b04118308c116e7d21056f58cb616b20d992b945f4b63fe60b0b040583c2c1a560a5b074d8a80c1eb1792d85b5823ac1016090b0ff983d2c1e5677f4a096da824a7497e2d914e9f632bc5b3c51119091b34b51a3e62ab16c224c154609a3184f5e8b611361fdb11155a8b613260dc5222a8fc5c992a0982a116c2bcc1b8a5f8d3ee688a741a62093135a6980b414b6095b04058242c3fe60f2b25e6580b610460c23234a8b40c979a0d2b04558202c1a16089b042d82f6c88aa085ca5e6c20046a02215705a083c8417017dcd85658272c1b96080b048583c2c1a560a5b070582a6c1c7671cca4e6c7ff469f971cd922e8208cfd9a0c22a0e6c3aecad997ecd93c18c10c4c2d6ecd86d38305c580231d2ab66c305c58026a0ca366cc50c161629bd1d905ab3618464acdb7a68264ae59b0b3b055d83cec1d760ea7077d8e902d99b3241050e53336184e0a27079d832ec1d4e081718e95633678a270cd049852336e49a574cb866c3624488208d12e468e6f44642428cb7a6dc93440d94f4d84bc8265416f1574d84c98362c5fba080b05418e0cad69b080127c697e34f51a0d310498951341da20cd12e468e6f4c29a09431115821745a06095b05c08242c1e56331cb0a6c20041046373b04ad82e0412160b411dc2559361d0e0987079d832ec1d4e0afb040b95a52e49b082306118390c4b79424d861d838ec12160f0b07058372ced19544d8fed820ec1876080b05058242c18560d2b04958382c153639bd27fa57e361b1650552fca53e36fb1a245d0fed830ec1c76080b048583c2c1b160e0b06e598e361a62768d04985f636bf2a0d31049899634737a4015388a5963615360e9b048583c2c13960b0b3b465c6363fb60c3b04058242c1a560e0b054d8e6f48731768d8400836242f220d911e215ea3612625a8d86c48910411a25c8d1cde8b1f4851b3325142082d22b91b080106c482a6c1d36090b07858272c16160b49142082e02911b0b2914c15c23611360a9b074d8202c12160f0b06a58272c16166fd4ab86c34c41262179106c88e90ab61b0c350fe65ac361b260df3077982f4aa61b0e1d19d083032861b0ebb0fdd95832ba1b08011cde97e5411360e9b04988202c1e160d4b05858b5341411710d855d8dd141d760efb060b96a9449c16e0d8be28c0da9c1b1fc525325d836100a0c94ab06c30041622178106885e836178a0b2d114c5a8361df60da7060b99a5449c1620d8708837f44af23782ae06dad9448216c0d868a83c54112a245d0fed830ec1016090b06c5834ac1c1663f4a806c20041b120931069882e443f223c42a7fad1fd41eb177f5a91282d649bea0f58a3fac20041a624af921cc94e9416820d1d078c58fd61a6e089f18a1977d616b279f507ac537d610020b0907848328411820b80bcfac200493ea216305c0527d610020b410698547d6141e09ef36ba507d61b3e080136ba83da411d20bd7050783a3c1b3a0cf9347a9cbd41ab14af5859483742e5eb0d2b0795832ac1016090b078582b2c2f16095b060d88a741a620c23047a87ed2d1eb0d8904798225448ba1fdb041d838ec10160a0b07858362c17d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54e3840090e0c17020f2b06558242c1e16178b060d8da8ac1c76c6305ef822dcf4c67b632daa8c50cd81a76833ee688a72f6c75e2d046f820bcccc60c3f32b182be41e9e5963044a891749f1a0c3b1d108c50acac76cf9241282a5462655963b8b18c50cfb9a7e2cb8b1c7fcc1c160b0b195d8202c12160f0b052d830ec1d364accb331c2bcce30664acbd31c24541a2a08c505629f18c175e0b6f248e8237af8c776832e31d6d5462856c63b1d19068c122a08b7046282b1462a24bd52fd183aec2ef6704331f883dbca55a4e0cafd1c369cad9a5e03050e949942f5e0eed33d25ee8e17120b3b14e18dd141e760da92b8c58e8e13261ffd0401836dc2f860a5b04ad82d6c71c6080b048583c2c1bc20acb0ff58212c430e1fb4a0d1c22dcfd472a5105089f734453a4f552fc693e34a89a245cbd51c2bcc48355aa3860083dc415120da10420823345b9542a385ed957b41a1608ab14f95328e16de52ad34b69b83489470ea704d382e9c1e760cbb05dd85fec3fce0bfb06b38245c158e5722a791c9174e31a096eab91c300417127d2304e083b041b824a4305449a0742fe2224129865f48e1802091d042087fc4174209a105449c48c1bf25e232da48a4841eb9712385c4839c4d44608c904ca8b842bc470d9306fc9160c1a8a0ae5264e9f09417a6280b04785a88ee8860b88a511c2fe416de4143122e9808c3fe676ad040582ebc1a560f5905ac85fa415320d9905cc820bcb9da464307a75808e10020c0105c495b0c15120da10488831041d820dc105c08366416b20d2b07958202c1216089b04ad9c70c13b2681d2986835b4b54a08c90754826a44862621d04175c70e17120f4f3061820bc15f26c43046483b941d52409cab61c200418020b8906c98270410820a2104d085e8417027b4307a79830c105e44ed057c82f4c12da1f830bd29bb2447ba3133064c85f24157160c3854c82d641a560f2b04058242c15560dab047582364b9597b4384c98364c13b2509506c882064d03a0b2b07958282c121609ab04758c80415a609b304b282f4c192a096d069282c9447ba0baea0a1c7f6c1876080b0485834ac1c164efcab21dc63448b96643a956832fa8c870ea5064282be41ce23132a521c300417120ec104e082a242fe208c93621c35b4174a0e28ba21c39c47a02239cb221c2bcc48ba0cbf29569c6349c1a096eb821ce404dc1a52ad0bd75010e1db609db06ed8202c1416090b0ff982b2c3f36178b04ad94034ae1a6582b9c1c20041a626efd049850e0e10020f5905ac9e7d42f16090b0ff59af92cb07098306115160e18020841138087fc417420e44b8c1d3bb4628551838ff982c2c10160f0b05f58296c1d366810bb41c264cb6aa428304058362c14b6500d06118372c8cca0c83132450a0e15961fdb242e5720e1616373b346a95872e907229d05658272c1b96080b048583c2c14b60a9b071d8b9aac107095b05ad8242c1e160f4b042595c0aee077a2d041155c0e16125903078451c0e17de51f50ff756c0ef25a730328769ad32e6070d8904c9828945a85430386a69e40afa070c1f0bdf9840ada07085d275a836f46cf15503845e826f4fc0a0822bc81de4741dbd59038400834c412620d4116a65440e4efa1f84b081c22dcfc05410384a6900d2fc07711d35015780e198e0da712708287417120d932e06890441ae63b52b501c264cfdfa0953078e83a742f260c53067b833e41cd20811040096274f3fa1fdf04a69817410161ff305658216c97fa0b81215e9d7f416960f4b0be18282c12161f9b0bc595c3413054bfd86c48e2e45aa23f310fda82ca43fd60b4904858bdaaebfb42bd1f0b83d2c63222d90bcfec3934c0ba080b0ff982b2cd73a500d153e9dfd2fdfb0c7f2b7e82ddaddfb0f412aea53bf615366e64bb7ec8a74a01956fd8408823e41002607d050092bf2d5fb56e5046452bf61cd2637d3c7e891743fb60e3b040583c2c1b160d4b06e583c24f6fa0b08bc7ec2004e6fa0f4b048585e2c12b66f3d06988350416822f34b7bec3624169209911420830c4189a0dd0bdbec20041b120d41075889152e6fb0f092c9e82c22c6fb080106c482bccc9da58bd35d683c24161208c106a083ac4c8fa080b056582aac11360b49066c82ca418620b8b0bc587e2c10960a0b04858342c1e1609ab04b58236c1bb60ceb05ad8224c1e2620f313d982a9454e632e8b23ec36241b16605d06188313416520dd13bd482d22c0fb0e6937de943b4fb7a65bcb7dec200411360a9b074d96db41016090b07858362c1a9609cb058582c249b7a0b80beded93b4b13a6f3d2c66536f61b120af12eae82d22cb7b08012c4e906f4857a0b810ff993bb410166f3d302e506f61a960b4b07a58232cb17a506d04058282c12160d0b379e87fcc1c560a2b0bc5822ac9fe942bd8400836241e120b09059083284c8da0b5905648f4d41e5558bd86a58332c5ee6080b078585f6c11263373193957cf6acba4e3cb79ec3624189a0e4d2b2e938f45cfa609d0584964f476a273ed04858b1f41516178b229e9c074a2da0db105a48294470a9453d840097574bd39593d84008362411820d41075883d644f060b49079582ca47a694e3d840083624132679dd06a582d2c1e9608cb04058282c12160d0b0ff983a2c1c56089b042d8322c14561f9b0bc5823ac11565e6507ac82d64f1ba4bdd050082d04663a0819042c830c4157a0dd105e1832a413066bdd87198325297bb080104c9941b417020f190bcc83c841dba0c3105e18294419861fb31c415e77610020f09058494b743fe60c0b07058202c1416090b0615834ac125609cb07ac82d64c1ba08c106508d5f4a2da74eca96ec2004efea0d2b07958202c12160acb0bc598374baba17b12f4e5e37610020d89065082e0416824af506185837610020d89078482c24caba080b0ff9952b416560f2b05058242c1496178b2eae82d2418e20b2906a0830c2babb080106c482b241d622d4d06185957610020d8906c58312c1a5654ad07ac82d64181608c106508282c18e2) (ReplayFast.packedGroup 6 0x8230bdf9dc0c5c42662b2fe5950aacc57080106c48264ca6960cc3056e87ecc2f660db5064a832d411420aa1050482aa440d1542b84008264c1a3a0cbd072197854f4aa0db5071983304192a3c6107b257f2e1002099322e59032c2ff20d1d05cc832f41df25e153d2a88acc1b6a0e330519833041e820bc8b6e5c7fcc6e762d03040582af47fd145cb8400836241326696520a19d394f6960d2b059583cac11560cab04058282c12160d0b0785827ac1136085b0be583bac11d6095b04658306c44562e2106119032c1a3a0cbd2f0a9e9541b6a0e330519833041e823c6119ce5032e1326534b066182b743f660db325b2836d413e20cb4bda5c3d6416b20b9906cc9d5c43f5d534b869583cac1016090b044d8256c4e3a085cbaa5c32fc85f2654badaa8c50c8ae5794b852d82a6c1c766acca4a5cc50cedf9714b842a8b0043fce0c17050b83cec1d760bbb26ba5d92e189a5c8318a1992b28c970abb301a9ee8ab4975d0b07b982154580217f30ff38305c142e0f3b075d82eec1af60abb06fd8f1f413264b8b05118388c12a60d5305a985edc1e3a17930bff8244c1db6080b0ff982b2c19f2229d18a19010a971708b70bdf9e62aa7170bc507349e834b31671331bac8208c1846080b211a8226c7e35798b863f9262ab3170bc514589820a931708f9060f9822c8ae6788b2745830fc1b8a6212a745d09549daa518322a988a74e2664653040587fac5076089b0fed8242c12b60c23355983bdc1c9e7073310982054e565788b873482714c95a5e2d2c4e96c0cbe79608b84b09cc2c10220a110687825dc187e3037270697f5416de0baf066f83d14e959730b87af8327c544224bb17e39a1caba170c01048e820c4fa060c09073f8f1f4b81671f304f4837a42fae0e0f04c78213c19f24e0b05088343a9c174573078783534ac9a0d0f18a8941cc84aa4ed528c185fdc16a245533ef993d32b8170c01048e83d5411aa0cd5049b837bc3f3e095f067c927cc1d3e0d4d266697694d2da0ea704d383cec19761fe70413937cc193e5073212a93b54a3060b5122a983a34fbe7229d05218a0ec8ca54df3864f8a8844976373b06818290c2fea5aa50646527ce97aa0c9eb8f9c264cef666ef307a98234c19f24c12b779c23e4a4e60d37076f929cc17de45731e9e56bceeee65eb33a4182004ab3a0931066883b44b91a7f7304058296c1046222b04a1820ec1c76085d050583c2cd1aa098b06e5995cafee708010ff983a2c15966572bbb9c200419e60895122e99344ab3a1fdb041d838ec10160a0b07858362c13160dcb0498833441da26573b7be82e028ae75b552f398225448ba1fdb071d8202c1e160d8b06e594032bce709933b4188a7415960dcb23328202c1e160a5b071d8e62a94e70bef2e318f4f2a4e70a112cb690c0c57ce447328c1921cc9eaa5473848a82314dfa54473868a8225498a65072b439c889c524d487386a687fbae0e70d4d065f541ce112a245d0fed830ec1016090b07059c4caef6708f93a0982584f8266bb2bdd9da5b4a55a44a2b5d9dc74c168a0915068a82054116e66b306e28231417de0edf3b41830fc11be78a5388695b341d760c7b0bbd85e1c148e0be7265157ace1b16084b040583c2c16b67702b359d65b4a306713304059cacad56734fb159d82172e5670d8904c983714118a0ac52e99832b4155a0c490fc99e40c11fe086f3c4a83afcfe661fb50bda8ba5c17aa4eb4bf99c5fac3fd60a0b04858292c16361f9b046d8256c18465333056e833741599533384c185e8c5a361fb10766574ce1b12099337e98249410920853078f87fbc135e61333c4a8207ae2670d8b05f59194ac267089b251985e2c1096090b078587fac16b61fb50bda8ba5c18460add275a528ce1a6246530bf587fac18360a0b048583c2c19160b1b078d87e6c12b60cab06118208cffa60983042e87f64157a0d58bfe9c337480aa2f3ab7e9c2004b19a4ed5212a9194c17d617eb0ff58306c5076080b05058242c1e160e2b044d828ac12b60cab06119274c1a3a0edd06ac83c8410b149d390218ad5ae3a708b706c49694c18920edf3c8e965b4bfca78a5388695b341d760c7b0bbd85e1c148e0be732a9823fc104a50d3044a9cb8ccdc6080b0ff990e0c1e560cab048583c2c2f160c1b23295434ed72a518324ca9a5b4a55a0ea704d382e9c1e760cbb05dd85fec3fce0bfb06b38245c158e572306779b99498ca0cab041183c2c18363f1ab2a9c2bccfc254553840082b2c1d9609cb04058282c12160beb052d837ac153617b53d0e8208c197a08a1065a5194e3f6a73830bda5694ef72608f306798225498a6625384c997e34bc5a0ad327c69513298a7080106c4821248e060bef073a97f94e5c666e3040587fcc870654e30795832ac12160f0b0bc58306c1a620f410fda5ee4e1b1209933b099444c85260a25071291c0c17de78a5388695b34bfca6b95075d8217418f6177b0bc38291c17ce550334b694ab41d4e09a705d383cec19760bbb0bfd87f9c17f60d67048b82b1cae460d6f05cc9440a85274f553ee69658cbc5a229d041783d3ced060af9046f99a74bc06696d266694ab4f14a564d075d83a9c134e0ba70fdd831ec2ef60a07048385e1c108e0a4705e382f9c1e760cbb05dd9328c2ff60d070ff382c5c17f60c8704138359c122e0ac704c29288aa2276213078f82fbcfc275fe528c19ae54abda6de2bb09c20942f8a1fc5310983c7c1ade09af05f79dab4bfca7de2b109d3d54c95a0c3ebe09c264c1ea608d32609d8e8c17bd741384c993b8c168a08250be287f148fc61ffd040183d4c11a60db7058e83bbc2f860a5b072d8256cbc120b5aa3f1dcf8c15e60f1f043b823fc9e4573e3b2f1822dcebc60c1f33315f78ed72a42a336f1c2174aa060f12baf1c3c7cfd460c3eb2f1c264c19a60ab7047f833bc10de6821076d82f6c10160d0b0ff9822ac9d594ee3bdd185efc183e60e2b371c222c1b160d2b05f5834c440ae0a50b971c93f4a9c61ff30405834ac17d60f590bda83064da05))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dcb3ee69c994453a0f2b0498834c412160b5107488256c18460d03051f92fa4ac9a530d06b682e24d2da52ad266683a9c134e0ba7046483cec19760bbb04f683b942ff60d070ff38209c122e0ac7121885ea2d10f0d3704a690eec125a0f36b043c9944f7754087840083a842f320db505ee82172ee0f0af3077e9460cb2da538abd83d841c163a0a9d2ddd827141bfa0eb92edd8296c1cb6095b05ad8202c1416090b078587fcc15960e2b051583cac1096412cb083c39fc10020d89199e96fec3fca0a15068a89174c3f652d5154187f6c10760c3b071d834c410160a0b048583c2c11160d4b04c582a6c1b96323d2d799001c2f120ac906e89801e164279a4a003c20048bf60d88affdc363c10be73faa7fdd0c3493f577fbbece9ab34919a09312126834c2b7f709c506fe937ace9f573fb85c4824741b2609ad06d682eb41a5e0ecf0ff683a9ca23a09a6a2fdc2d2414a20b2906a09e69293f70b89077d9b3eaa3f744ad2b66587ee3fca0a15068a8917455060c3b071d8242c1e160e0b06e58a2c4c7196afb85c485fcc192609e705f383cec1d760cfb367dc369c895a3a40ba7ddfa8ca3065472b27ddb5ec163a0a9d06fe82004bb760a5b072d8256c16b6080b05058242c1e161ff30565838ac14560f2b04258a884453a2b5704989e7d41e420f59046282162daf70e7f05c48364ccd767c7b04d6836b4175a093f060083534103a0ea704d38369c1e760cbb075d82cec184e08270bbd83a241312527b042082f047515527b860087e8418c20a8cbe3dd0eeccf7617f306fe9e1ecb495547b8479833cc1a2a505abc3dc28fcbb4a0d4d23259bb341d76177b370682624a0ca08ef0fd783d14ac864f1ab3ddc37f4be325a4abdddc284484595bbb84c982e743ffa08030797837f46e7943bb872b829fcdb755dbba4e68264adb770c8f34dd82154b9760c7f073f85efc183e76bab4ddc307c2f7e0c7f073f93aec13e60bf33b5d831b4e9754ebbae5d9daee147e08b7335dd7c6c647a089b054d83a6c1016090b07858362c13960b0b265d572ee1cea0c6d319d532ee544276fcba5dd92ec143e714ab25dc287c18020b8906c982f4c3fce0c17050b83cec1d760bbb06bd82c9c15760d2706fd82334e8b6084106d082a241a9a097117208e282c677613b0bbe9b4ec1bfa083eb69ddd4ec1bfa1f96ba9dd94ec1bfa17deb29dcfd741bfa0d0f04ef85fbca27608251258544eea02a24b0b09dc395c3f7e0957050f9af6c2fbe083f064f8243c3fbe0bdf06878227c17de643b05a2820942f8a0edf069b830fc16de0af33b259a06ac8770d37076f8f4f41c3a24e1388683a9c1d760f3b0bbd8349c114e0cfb2fea96a8c12c20baf0562992b4e9b60c3eb5edc3004123a0d93316d825741aba0b5d0bfe8280c1c06090305db87e3c163e0e5f0bbf837fc54a208af06a688a048c3a0ea704d383cec19760e8706138249c1e4e08cd3a2d8210417a24f4d053083a32c5b70c8f06cf825fc173e0a8f37ad9692ae9b70c0106a693334863a461d12709e2941d76177b06938229c119a745b30ad82102deb70c01050883534999a431d230e89384f14a0ebb0bbd8349c114e08cd3a2d82104c2b60c1f073f831fc116e17bf24ad82d1494b664433b8d5256e9d3a5aa317919f16ac2b70c01048e8364c104a73e5262d93a74107a0c6304d085e841eba372105e95296e168a0825060f9b16c18fe7c5ba42d833ccc0b56c5b86db9516a98b75b0d18705d16e16e22dcaaa2dc362414920e49069b821dc15e6605aa42dd816c11e6505b844a9894ac0b75f8d045b9026c4ca2781b3ee69c1cc155e664305e788a748c3a4ccd35069a5b4ac9a78a5057c834c412620ebb07538269c174e0e9105a882f1c1e760cbb05dd85fec1a0e1fe705fd8209c122e0ac72f8c82e2418da4a9b344d96fac13da0eed357e52a6e17120e9506ca8322411120e2918ce5726e18020b5104d0824c412222fdd0760837041a06530cb44dc2e2465425beb04648a7442f51409bb8b18e30c8e355f1ba2b996d5454414f1b8bdf9dc6ec836781b04a69ec6a8e3740153a4a5ec6ea6365e2d071782be4b2c60ccea98dd78b4c6370a112fc69b72c16ee421b06ca820943f8a754b04b79658cfb9a229d069883534d2da71e505e783a44ad9a09a7061183aec19760d0305038321c15725f19063694c34146a0c35064c5086eacaa0e2f3a0d9306ad83745732a0d5306e8ae60a3eba0dc3534cac5541b86a6828fac83717f306bf9e06e129a0a1132565a06ebc5a64ad2cb18278462863af70ff98302cb6aa32bb04058282c2f360edb062d9a8b2b7d70d93054a82794626657c105e98354475221f830be694c329bd73c7d04008362413266c6b076f82f7cbf1a776b3e969c3aca9d60d2b0795822ac1016090b068582b2c3fb608eb04ad8232c5de208231ac082b4c3f660d310498832541b92642524468e90aa9d70f5905ac83b7418460a5b040582b2c9ed570eba9a5821741eb20b59054d8242c13964f6b97789e7d2eed70d1d2ab58208cf1ca373b052d8396c12b64a9d374e8202c1416090b07158226c14560f2b27fa555ae1b120993055e8350c1c860b59069583cac1156080b04858342c3fe60acb06b58226c11d6095b04658bbc4bc2a0c230719832541a620931065483d9463066424b635c34b41cd20c7f239583d6416b217bf04008264c81567d2d365594aac10ba089b064d82a6c10160a0b04858352c18560b6b057582fac14b6092b06f58316c18760c2338d5836d41d425aab05c0832d411820b43050482b4c1b0a6bdcb8d5c200413260ac105c0820d4e7da0ca133b683a0c19860a09078c87eccec195aab840083a84196a08c3042c54aae10020edd05ee8246464fa620cb655c2004e9ca0823141d8296c953a080b07158226c10b2085d075082f741b6940ab840082af41b7a17991b9d8a0ec1b6a0ac105c051cae1a560b2b0795822ac1956080b05058242c1a160f0b056587f2c2f560d6b04f58226c10b61fdb0be583bac11d6095b04658306c1846) (ReplayFast.packedGroup 5 0x245d0fed830ec1016090b04a6834ac17d60e0b33d35739e143e17bf04a68ccf4be36676737b39a39cb1cf0e6926535a39e2f7e4b670bca87e54104a75a7318d93fec1aed6f67abd3839dc104a0b69275359d9e168a6b672bd39219c9d4d6b6784e292d9ec6ce72d505b49d69ac6cf66a705b492e9c78820d77075d833ec1bf60d27045383cec17760ea7050b9b09c119a4946b0b3c38b4e84e0adf2a339d99c16627466bb33c20041b121fff0bdf9d19c1e6208b1071b83adc136e0bb70fdb9019c9f8e5a4b05b48275ae8cf094d38335519e10020c813c335119e15be7867867c825341cae7066a433c2da41ced70678bdf8284488e674faa033c20041b1217bf0798822c49f8e4decabd3c39a4fb4d67a7854d9ce9a8f4f0b8906c9826b41b5a5e46a5d3c3154895973a78bdf8e30c16b26e6535135f69e2f7e094d2fe383044dd4d75a78bdf822dc834e082524d38335cbe365ea6a4d3c5efc18fe6d7b04b09f89a834f17bf0fbb9711abd4f0d4d062b5ba9e2f7e6106a753c323c1b3e08f93353c307c173e0a8f365356a9e2f7e6347114e82b2c13960dcb04058242c1e16794ab653d149c15bd4ca786c485efcc84e08112fc6834c412624f8d2a2689174b64e39bd044d82a6c1016090b04458352c13964007142082b24ba195b278400836242f7e7dcd36e5977d41a560b2b04558202c14160d0b06458232c8a8d452784a69989c18fe0e57045b82844ac4e0c0906fe9f89e2f7e4be9075c9b11cc88e64faab13db09cb84d6627a6138395c16ee0e1125135a89ef84e0f58a513c5efc18fe08b7073497f1cf60d7c27a0559d91ab84f0dfd2d255b09e44fa0b76a613c3024df8d742786cf99f1c15bd6427bf238e6f411360a9b074d8202c12160f0b06c58272c1616494aafe3c33e4cd756fc7879690eea9f8f0c0913f38daf4b68d67c7857983bf4191e17bf073f831fcf38e55c736e39771c16ae7ac6aee3dbb1c47ad6dc78fff8387cdd8e091eaae3c7ffc1d6e6ec704db5e71e18120bc50596833e4129a0e6906088395cfd4a320b3b835bb1e15be5ac705b48225c13ae0a773d63c33e4ae8d5ac7850f823e4898e089704eb82bdc192e0a77047b8375cc98e0e2d06e29391ac98f248b2d255131e12ae0cb704bf8395cc18e093706f799d1ac18f0c1f33a385f5c129a534706e282844c9a9574784a69821ace8f3c7d304351d1ecd760d4d045f56d1e10020d890798822c48205534787169a21ac68f716315109dfec11360a9b04058242c1b1609cb31c65151e800e178905649801cfee5494786c9831b4bc8e4c5b077692792fc8f0e4d32a55791e103a0c550ff65391e129a7aa2bb23c7f6c10760c3b04058282c12160d2b049582a6c1eb20b5919de9021c10b15c47b35d9cb52d88f0c7f060f822dc2f7e6c1ab223c253487765787060f97c6c147e56cd38869e2941d760c7b0bbd85e1c148e0be73dd955e1e183e547b2f8d92e1c1d7651fb051f52e1e157609c705e38219c17ce6a1d047782314bf2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f306a691e9caf4e0ea706d385ddc1e760ebb05b4820941b8e0c270fdd993ec12c2547b2d5399f9c122a5c9b0546826342f425bacb3f3c5efcbf1a7dcd114e9726c1a620e912ffd54f9e116e091d06c985efcc2ce0e57056f99f1c1afe17f33b7382c8c1e4609d304a68ccf4be364747045f9abec168a08252c7382bdaedcf17bf22339739c1a2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdfd04ab820c4196e0c8f053f88f5c17120d9329f3826b41b5a0bad06e982d5c1d6e085f0fbf9d85c1c5a4466bb0bc3004123a17bf056f99f1c129a31512f8d833fc127e) (ReplayFast.packedGroup 0 0x60f82a3c11f20e7f063f82b7c1b3e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 65, 86, 99, 113, 168, 193, 200, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h65, h86, h99, h113, h168, h193, h200, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b43 b49 b56 b84 b96 b100 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
