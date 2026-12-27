import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,false,true),(49,true,true),(45,true,false),(60,true,true),(48,false,true),(48,true,true),(31,true,true),(31,false,true),(47,true,true),(7,false,false),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(49,true,true),(45,true,false),(60,true,true),(48,false,true),(48,true,true),(31,true,true),(31,false,true),(47,true,true),(7,false,false),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 4496334851) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 13087318147) (leaf 9329238147))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (leaf 85222151577731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 48932092846101)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 101715094462601) (leaf 119307280507017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378251) (leaf 3959644179)) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 122606352326811) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56627600613383))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127005875298439) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 35737416605737) (leaf 106114751783081)) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661720085) (leaf 64324987297813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 134702322573461))) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 65424767508519)) (.fork (leaf 34638307680295) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 110514274869385) (leaf 114912455614601))) (.fork (.fork (leaf 114912455598217) (leaf 128106595131529)) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))) (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 130306155323533)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 61029271330891) (leaf 52232104534031)))))) (.fork (.fork (.fork (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750395977) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 140243660158007591654981776))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 46734814781461) (leaf 64327135158293)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470487))) (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631447)) (.fork (leaf 118211661586583) (leaf 135804116164759)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142662397308512430458568904) (.fork (leaf 1794139) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551))) (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690018337) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 15504023779)) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 64328208785445) (leaf 130307766132963))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 65427989127267) (leaf 65428391780451))) (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))) (.fork (.fork (leaf 141303419363561) (leaf 132507191877809)) (.fork (leaf 141303419347177) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315707))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768245) (leaf 141304224768221)) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4366867) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (.fork (leaf 4325663) (leaf 4210983)) (.fork (leaf 4227369) (leaf 4260137))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4276563) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4260185) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4342113) (.fork (leaf 4211055) (leaf 4211063)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4456839) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4456903) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767))) (.fork (.fork (leaf 4456919) (leaf 4538839)) (.fork (leaf 4424153) (leaf 4522457)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 9663832080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 9664421904)) (.fork (leaf 14698020880) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))) (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1597459)) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 100066832859176))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 13087637548) (leaf 116559775957036)) (.fork (leaf 117659287601196) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677884462))) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 117659824472116)) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 117659958689846))) (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 131953610063926) (leaf 12214755382)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14228611156) (leaf 14362828886))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 15772254284))) (.fork (.fork (leaf 131955086458956) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (.fork (leaf 14698578004) (leaf 14227955796)) (.fork (leaf 15772319828) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 16107044955) (leaf 16107921520))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16644923512))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (leaf 16643981427)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644989048) (.fork (leaf 38387613732) (leaf 38521847846))) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 5374525))) (.fork (.fork (leaf 5456447) (leaf 44834103871)) (.fork (leaf 5538459) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5620389) (.fork (leaf 5636775) (leaf 46847615557))) (.fork (leaf 5718705) (.fork (leaf 5800635) (leaf 48324190793)))) (.fork (.fork (leaf 5980881) (.fork (leaf 49800766029) (leaf 50606170703))) (.fork (.fork (leaf 6259443) (leaf 6341373)) (.fork (leaf 6423303) (leaf 6505233)))))) (.fork (.fork (.fork (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))) (.fork (leaf 2348900355) (.fork (leaf 9866092675) (leaf 9866109059)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 78582687194285503361908741) (leaf 109411004637315))) (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 40134926082057) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 112711552835717) (leaf 46732801155093))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 100615985488007))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 6107127819)) (.fork (leaf 12550643867) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 88521357615255)) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 55528357404677) (leaf 125906229502117)) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 26940786663433) (leaf 89464347826474012186542088))) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 95119232770189)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 131403384971407) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 29140480991253) (leaf 93091568025198314593337364)) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733156) (leaf 131781917195878797998850196))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 100617327796375) (leaf 135801968418983)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 106115288719529))) (.fork (.fork (leaf 136902151184567) (leaf 67623924949019)) (.fork (leaf 138001260044443) (leaf 96114251522628260181950494))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 136617030250594996665729156) (leaf 137220976660575446774595718))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 44535120453641) (leaf 44535120437257)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 119310502125765) (leaf 128106595147913))) (.fork (.fork (leaf 119311039013061) (leaf 119310502109321)) (.fork (leaf 119311039013001) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928820162573) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232104534087) (leaf 100949364644900102929465358))) (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 52232641372183) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 135804116164807) (.fork (leaf 142057860602720521998090390) (leaf 53332287332377))) (.fork (leaf 53332287234073) (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 144476007398866557538582734) (leaf 144474900589715786290544798))) (.fork (.fork (leaf 70925010329689) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 16309313731))) (.fork (.fork (leaf 16309313699) (leaf 107598678076773038304034852)) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 136904835670185) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 141303419363565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419347153) (.fork (leaf 132507057660081) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 136905775554777))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152333840858011647692439736) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (.fork (leaf 17114816699) (leaf 68727732084797)) (.fork (leaf 69827243728959) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 4243715) (leaf 4227333))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4227341) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4260135) (leaf 4243763))) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4211007)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4342101) (leaf 4227429))) (.fork (.fork (leaf 4260215) (leaf 4473225)) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (.fork (leaf 4440491) (leaf 4555181)) (.fork (leaf 4473269) (leaf 4522423)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751))) (.fork (.fork (leaf 4538829) (leaf 4473303)) (.fork (leaf 4456921) (leaf 4473305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506087) (.fork (leaf 4506097) (leaf 4440565))) (.fork (leaf 4489727) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 83572547584016))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 11543928876) (leaf 1532051))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11544059948))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 98967321215016) (leaf 11274772520))) (.fork (.fork (leaf 136350717116456) (leaf 112161729380396)) (.fork (leaf 136350985551916) (leaf 13087653934)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (.fork (leaf 12080078900) (leaf 116560312827956)) (.fork (leaf 12214296630) (leaf 13087719478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 136351656640566))) (.fork (leaf 1925307) (.fork (leaf 13691805772) (leaf 1990851)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 13691150412))) (.fork (.fork (leaf 13825302606) (leaf 14362173526)) (.fork (leaf 942171) (leaf 37850546188))))) (.fork (.fork (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 39058980934))) (.fork (.fork (leaf 39730249820) (leaf 40133034092)) (.fork (leaf 5046837) (leaf 5128759)))) (.fork (.fork (leaf 42149421623) (.fork (leaf 5210739) (leaf 42820592185))) (.fork (.fork (leaf 5227125) (leaf 42954826297)) (.fork (leaf 5292669) (leaf 5309055)))))) (.fork (.fork (.fork (.fork (leaf 5325441) (.fork (leaf 5374599) (leaf 5390985))) (.fork (leaf 5407371) (.fork (leaf 44968337983) (leaf 5489301)))) (.fork (.fork (leaf 45102572095) (.fork (leaf 5571231) (leaf 5587617))) (.fork (.fork (leaf 5653161) (leaf 5669547)) (.fork (leaf 46981849669) (leaf 5735091))))) (.fork (.fork (.fork (leaf 47116083781) (.fork (leaf 5751477) (leaf 47787254343))) (.fork (.fork (leaf 47921488455) (leaf 5915337)) (.fork (leaf 5931723) (leaf 5997267)))) (.fork (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583))) (.fork (.fork (leaf 6161127) (leaf 6177513)) (.fork (leaf 51277341265) (leaf 6431319))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 5 (by decide))⟩⟩, ⟨⟨(sz.scStep1C 6 (by decide)), (sz.scIncC 6 1 (by decide))⟩, ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩, ⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.holeEC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.scStep1C 1 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 2 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 3 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 7 3 (by decide))⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 8 3 (by decide))⟩, ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 3 (by decide))⟩, ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩, ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xc560456802b43e581e5a172d81cb06cb4165a032c1d2d0696e052c192d0496804b078b41c5b0b160316868b41458045bc3858185a042d0c160416800b61fcc0fcd0be681f306f3705e601e6877341b982b9a05cd867302734039a1ecc0ecdf0b66036686b341598059a1ccd833301334319a08cc00cdc3e981e9a174d03a60da682d36034c1d4d06a6855301537865302534029a1e4c0e4d0b26c0c98349a0a4d01260e26e0c4c044d0c268213001343f1b07c60bc681e343718171bf01c60ec6836342b180b1a198d8263006343d1a0e8c168d0346e1a8c0a8d0146872303234091b0c460446802343e181e1bc2e180e1a1b0d05860186874360d0c050d0c868243004370f060706858340c18341a0a0d808307034181a040c180df0406000687fd41fe82fea07f586fd02fd407ea1df40df5c2be80bea19f504fa00fa87bd60ef416f5037a86bd02bd780bd073d419ea04f418f5047ac01e83eea0f750bba03bae1b740b7501ba875d035d42aeb02ba0cba825d402e83cebf839d059d40cea1a740a75013ac38e818ea04750c3a043a801d70fda07da85ed40f68376a0bb580ed076d41b6a15b405b5e19b409b500da87ad03ad42d6b035a0d5a82ad40568396b832d012d4316a08b400b50f9ac1e682e6a07350d9a059af80cd074d41a6a05341935049ac02683c6a0e350b1a031ae1a340a35011a870d030d4086b0c1a041a800d43fa81fabc2fa80faa1bd505ea01ea877560dd415d502ea86750275700ea0f6a83b542da80daa1ad582b500b5439aa0cd404d5f86350235401aa1f540f550baac0ea836aa0b5501aa0eaae0d54155502aa86550255402ab0f2a072a859540ca834abc14a804aa1c55062a022a86156085400550fca83e505e5703ca0dca82e5407283b2a0d95856501654332a09940195f0f4a074a85a540d28352a0a9580a507254192a04941895c1128012a1f15078a0b8a81c561b140b15018a874503457814506454122a01141e15070ac2c280c2a1a15050a010ae1c140c15020a860502054002b0ff207f285f940fc837cbfc17c807ca1de506f20af28179619e409e500f287b903b942dcb81b906b9415ca02e41ce50672c09c831ca08e500720fb2f07b20bb281d9436c816ca03658759035942aca05641965c12c802ca1e6507320b32819961a640a650132871903197c08c830ca086500320fd283e9617a407a50dd282e900e970ed206d2856940b48334a09a5806907a941d4a16a406a5e1aa40aa50152872903294094b0c520452802943e481e4b85c901c94364a0b2403250e92c1a480a4a192504920092fc3c481c4a162503120d128289602241c2506128109060970412001287f141f882f8a07c586f102f14078a1dc40dc5e15c405c50ce28271007143d8b07620b6281b143588158b80b107314198a04c418c50462c01883e8a0f450ba203a2f86d102d14068a1d440d4502a2c3288128a01450f220722e164406450d22829100914388b06220222861141088008bc3f081f0a178503c20dc282e1603841d8506c28561016170cc204c2806143d081d0a168581a106a14150a02841c85fc1908090a18850442004287c160f041705038286c102c14060b8741034140a0a190409050082c3c081c0a160503020d02f05020102870141808080a18058201000143ff20ff817f9c0ff037f20bf901fc0efc837e615f805f90cfc827e007e7c3df01df216f9037c0d7c82be602f81cf9067c813e063e7047c007c87de41ef02ef2077986de02de406f21d780d79e157805790cbc825e005e43cf3073c0b3c819e434f014f3809e071e418f204781879043cc00f03f720fb90bdc03dcfc3770177203b90edc06dc856e605b819b904dc806e07ae7075c0b5c81ae43570157202b9872e032e4097218b808b9e00b81f39079c85ce01ce43673059c019c874e41a700a73864e024e402721e380e390b1cc0c7034720a39011c0e1cf830e010e43072083800390fecc1fb02fb207d90dec05ece03d81dd906ec85760176433b304ec00ec87b641db02db3c0db035b20ad9016c0e6c8336604d818d9046c803607d6707ac0bac81d6436b016b203598756035642ab205581959ff04ac00ac879641cb02cb2065986960296404b21c580c59022ce18580859002c87e603e642f3303cc0dcc82e6407303b33c1b302b3205990ccc04cc806661e980e990b4c81a606a67054c014c872641930093218998226002643e320f181719f038c0d8c82c6406303a320d19814606464123201181e19c1c302c3206190d0c050c808661c180c19020c860602067800607fa41fd217e807e90df4c17d007d21de906f40af4e05e819e904f4807a07ba41dd30b74037486ba415d005d3f0e740674813a431d011d200e987da03da42ed207681b69c16d006d21d6906b40ab4815a61968096900b4879a039a7859a019a434d20a6802690e34c18d008d2186904340034e1fa80fa90bd481ea06ea4175301d40ed4836a42b500b53e19a809a900d487aa03aa42d5303540d5482aa405503953832a012a4315208a800a90f94c1e502e5207290d940594f01940e94834a40a5032520929804a078a41c5216280629c3450145202290e140614810a618280829001487f203f27f0be403e486f24179007921dc98372057240b9219c809c900e4e1ec80ec90b6481b206b24159301640e648332409903193c119001921f4907a40ba481d261b480b4901a487520352702a40ca48252402903c920e4985920192434920a480249f0e2406248112430901092004987e203e242f1207881b89c171007121d8906c40ac4816261988098900c487a203a2785a201a2435120a8802890e44c19100912188904440044e1f080f090b8481c206c24161301840e84834240a103213f04840084878241c102c12060986820282404121c080c09c08103012080900040ff883fc617f007f10df882fc00fc7877c037c42be205f019f104f8c03e03de20ef10b780378e1af00af10178873c033c409e30c780478803c43ee01ee3e177007710db882dc00dc43ae306b80ab8815c432e012e3805c079c41ce2167006710d38c14e004e21c7106380238f0c380438801c43f601f6217b181ec06ec4176203b01db1c1b602b6205b10cd804d8806c61eb00eb10b5881ac06ac7f82ac00ac439620cb004b10c58c116001621f3107980b9881cc70d98059880cc43a601a620531864c024c402621e300e31e163006310d18828c008c4386306180218860c41060006387f403f442fa207d01bd105e8c07a03ba20dd10ae802e8f86740274403a21ed00ed10b68c0da035a20ad101680e68e0cd004d10c688234003443ea307a80ba881d4436a016a3c06a03aa20d510aa802a886546095001510f2883940594703280d288294404a038a20c5181140614410a200501f91f83e405e440f221b900b9101c8c3b201b22159102c80cc8e099001910f4883a405a440d230d48054880a4439201923c09203122089100480f8883c46171007110d8882c400c470e880688814443220122201118784038442c2206101a11f05080108870441820082218118204000443fc20fe017e1c0fc037c20be101f00ef08378615e005e10cf082780078787b803b842dc206e01ae10570c05c039c20ce102700c70e08e000e10fb083d805d840ec30db005b080d843ac01ac3f85580158432c2096001610f30c1cc02cc206610d300530809870e3006308118430c010c2006187e803e842f4207a01ba1e0ba003a10ed08368056840b430cd004d0806843d401d4385a801a8435420aa002a10e50c1940094218a104500050f87c803c842e4207201b210590c06403a420d2102900c90e092001210f108388058840c430d1005108088438401843c08403042082100100fe083f0617c007c10de082f000f070ee006e0857040b80338209c1807007b041d8216c006c1f86b002b0405821cc00cc10260c3180118200c10fa007a0e174007410da082d000d043a8306a002a08650412800283c3c801c82164103200d208290602401c4106208110061070420002087e041f002f02078186e002e0407021d800d81f0ac002c086604130003021e8183a005a040d021a800a81c050039020c8102400c408220600801f01078085c001c0786c002c0406021d000d010280c3200120201010f000700e160006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8029714c300415b609db051582cac1856176b0eb58b0a67ce233f09a14c2d9c2d9a09e70eb38c0a64c122af11fe4cef2418012fc98a8485544160127c9841185a4a779329f119f84af263de60ca499e4c8584180123c98478826242eda1fb104b18ca442ba529c997108c7267ce227a090e4cd32446913ec98ffd873ec460136c9859d856ec66e13ac98b1482c725593165d058e4cb263dba0b1c9164cc2c479932a89050c4b326172a0b1c9a64c7b6c2bb6152b0f95873ec3a3626b09fa4c5ef42d0616e29ba4c248c29fa16929da4c2e142dc52b4984008239429e92349861685f5418020c2d132449526122a1d809ca4c2b6c3db631498515854ac3ff61cfb1e244d9262faa264994b88e9263a2a1d809524c28c4160132498a9587b6a449317d90ad34f126120625810f014d1263ad61f709224c58542fa93849858e854a43b013049840e8212c18960c5305298232c3f6615cb04b188e261132159d0b714b6261326159304b14962629e2161b0a8d828ac1656176b0eb58b8842c121f310bb84aa261802162905148f226163a09690ec04d226180230b1050c859a43c521d809044c30043ac21e610ec04dc2618c6086311a88e90418053309992087d8a46131d2d17044f4263fe61d55064e879524a13153d061e82c7252130c0115808558450013e098495876025c13172b1700898261856092b0515854ac13f60c0715b04b02610f63a711204c54ac11d62e209404c28ac601309fb0fd1480261802176b0475828ac2a561e6b04958cfc63ee223f184e8876027be315f104b1858cc3aa61eca9cf8c78242c1129f1957885dc47ce20b310bb58a304145609fb15b04abc63cd60b6b051587cac3ff617fb15b0493c6180230b10650825a476c21dd49fb8c24c42af12f718bba874543baa33710f2682bd266e30c6305768c9827ae317d91858828643c0615291e584a5c617aa17d50fca8ed827ce314f10bb887dc416623b409d38c300429e217bb043d829ec1456152b0f95879ac11d6172b0bb887dc42da209d113d8c582416621d8095d8c5f8c3c8933b18b0d823ec4d613db1860085eec14f60a2b0f95879ac2c36172b0fb8828646d630ac10ec049ac612061e031558cc2c414320c5d1e58c2b7416392cb18600879ac2c3617710f908c2c62fb20c189058c28ac2a561e6b056d823ac17aa2e21045085dc246630bd50bea8780c12060cdd042e82c7252630c01047d873ec1456152b061585dac2ad61edb1ce84c8c6180217bb043d829ec1456152b0f95879ac15b608eb0b958e7425fa30c010ffd8301c2c0e0a2b0a9587cac3cd60adb049582bac73a317d50ec08b88469a121d18515823ea7da30c0104fd82fec2ff60a2b059587cac185609db05b58ea0269a316c10fb8493461802156b0f6d8c3462ee208a105ea4fd4611f61cfb0515854ac2f761ffb0efd8c88246a30c2b049585cac1456152b0f95827ec180e0a7b19104f9461856092b0b95828ac2a561f2b04fd8301c14f620909628c2fcc3fe60c530f29820cc149620519bc8820727f2315f117c8c5db412c537918478825242a9215f095c8c2c2c119608750eb68258a5b231f310b044d646180214f1047d873ec1456152b061585dac2ad63be09348c20742c6a3d8106254ca4618a608ca9148c554c2e953c918524833b259231e8b05298312a49230c010a7887b4415a235a09048cc38418c53f118600853c43ff60c070b03828ac2a561f2b0f35824ac15d63be09288c300429e209fb0bfd828ac3e560c2b0bb582dac77c13a11843187e8c10460a231ef082c7258230c010a7885eec10f60a7b0515854ac3e561e6b047585cac77c317710fb8876043e623a209ef0c318c14ba0a430fb187fec14561e6b056d85dc43a9a1dd49b70c28ac3ff526e1865885e542ee2228105ea48b863e560cb116404b3862b8a08ed0b244938610c61fa304a18930261c308630fd18208c14461f63052182c7276c31515058e4ad8618c608630fd18590c12863561962087d8a4ac30c630b2182f8c3d19316191108318a42c316610ab0876025cc30a2b0bb58b8824cc308630fd18250c6c813261844682a343bc60a6c9630c2d0c3d1a086d0ff1858243d8a15649030c32947f4317450af84be863baa1e4d044649e86180214f10bb887dc43e6216d104e88d6862c121d810475854ac125531a18600853c415da1e6b04b5855ac3ad60a2b0f15854ac16560c2b065582cec2b761cfb04ed876043c0609d10e8a85dd43baa0b95058e87e7418ba1e8d04e08222414d939218ffd8a30414561f311f10c79ac2ee12e218a7882d242e9216089d10c33442c112a218e8a877526443394106314888611f61cfb0515854ac3ff61dfb1410c218c3f4616431d604ff0618c617bb043d828ac2a5608fb04fd8301c180608630fd18590c628139c18631823ec39f60a2b0a9585eec3ff61dfb13204eb0610461f629560c2bb4147609fb0fba87e8c2cfa24c1851182c727183167d058e4a30629e21ffb0b03828ac3e561e6b05758a102768316d10b044ad0629e208fb0e7d828ac2a56176b0ab58a10272831fa310a08c50616261f6290a0c218c3f460a431b20c23741639264184318e90664822a418af187d8a648308630fd187e7458831fc3058e4d106188a0ccd054985592508316090b6887dc24083158b046585e346f03096d04b149e066702158a9dc0c294c3d161ff499c0c314c109523818f3e82c727b030a5304854b60614561e6a9ac0c54442be125818631859f412fa390098c0c238c3ec5218184818a2043c052e818b98858226d03084b062982c2a75031d810fb885b042fa922818eb582cac13b52c8185b585dc26903097d0fb1492062a8a09a90f2c4a20618c61cfd057e82c7414fa1f629b80c5a142b9208989d80c73f416392b018e9e828f41639230186318240c3c061e7d0abe8e406163a29018a7e87d8a62030c010514858a470012e018f95829ea6c030c6305c985e4c3ec52a0186008286418320a290b14831a414d23801858e8a0063b023001853d87cac2e55) (ReplayFast.packedGroup 6 0x1fb304858572c2a120899059a85b8c2a8215390fa8498d6406a15090a99874cc2aa61d5306398542c2f960899059a82e742dc5203585d8832942de60a530fd98572c47112bd585b685fb267ab0a790bae82f0a7bab161b0b958d2226bab0b6d0ba28cb1273ab0b6d0ec44a7561366167312c24875618ce080104788b85417b216650f328de541222151105538769c6caa092505928b62411960acb0f658314c3ca61d530f19832cc2f6616530b1982c042be21dc904f082c642a121f990fc085ba26cab080104788e9c453f2081d04258312c18a60a530429820cc3f660b010af8827842b0a2b389bcac23c4154e1db11e8a8e9c4668a29f91d0a8207410961da704f38314c3ff208330b39857cc161608cb0fe58aa64662a096305b6831f43b0a15f10af08c122612b08010f508568416012f1585588e4526e2b09a90aa2859e2762b1d230b6289a92662b1d6d0fa2882e27a2b0adb17308b8a26a2b157d052287662722b1d230b62823e42aca1785061c4b856542a361586158cf9412553a158ec98279a542b27e5190ac2594724236009e0ac318c2f76087b1fe0828ac2a5609fb060387e8c10c60823152049f966bca17bb043d8cf961456152b0f35823ac539135e5977282b6c13b60a2b059585dac3ad629c89772ccc14620a350515724eb963c56096a9572cd99429e20c6318828a72444ca39210f35855ac1456152b0435822ec2a0e1f5b0f88822442f2a0cb10424831243baa0ccd0ab285454163a3749046e8c0943ec536658e7d854ac2ad629c89532c55ac64cb152b0e7d4899629e2310514e48e4843cd6096b0ab5828ac3c56152b0b558556c11761dbb04bd82dec3eb636a50bca832c43baa0aa10a8a82c743dba36251792858226d4b2ca5060049a966e920ccd0e7c85e542ed122a58f0e8c292794b17290bdc4b2963b021d151252c7754172a171d058e4c29618c61563053e8b4125e4b0c0106318d4943ec614fd0aee8300c3e42344105be4d49618c60aed0ab18591419da15650666826c43b8936258a788318c2d620ccd0bc483124149208ed0550855943ec60add1812c5f8c180520258600823ec39f60a2b0a95830ac3db62a210ec048f163f4624c504314b71617be0bcd04af4971618c632210601855f4661121c591c08300a7d8b0c010fb885dc419a23ac5845887602558b26610f014cb16570a1d889162c771c139a0ca69662c545418aa1dd49262c250c718b1623058e4a316180209fb0bfd828ac3e560c2b0bb582dac5c422c2899a2c982455e2264515b0827ec1456176b10a28b8847f9121458600853c42b221d9105b849916180214f10ffd8581c14561f2b04fd82bac3f46086304a182c742dba1dd50b8687dc416e21d9117104ae162e661f3305298554c2b66097312c2c586418b13985847d873ec1456152b0ffd877ec56c136858bb582bac14561f2b04fd8581c41213c858bea82f542f2a0b95149882c7410ba09029042c5dd4729221689782c757c2d9a16de9382c5cbc2d9a1f2e9582c581c56c133058bea82f542a2a2cc89682c5bf4180535058bb588024720b0a2b06588f882620b0c01171082d242e92176b0fb5823ac14561e2b0a95879ac3a7609bb0f55831ac1976092b049d822444bf21d81065885e5415420b710eea854342a2a35f99964823324bf309d117b882dc253f30cd90aec82f642fb216650f3287a9410ca1707117c4cbe616d215dc917cc7d9c2b4e0c6715bc4d3e616560bfa927cc7fe43bf21faf187cc2e3c41f31d430ae88bde610c61db913bcc57ec76f31e2b0fcd4ade61002372904c68c1a43b6239691d088c3a46ed216f517148e48469d21e750afe82c1c3d4e08e70b738299c174e1da70ab38279c154e08670bb38259c3b261ff91a9c820943c4a16ed1bc8820cc18660a330b198314c14a61e530ea985ecc13961e730ef985c2c105616530f658e2e413c20b0104888a2e271732b39145cc82e461733f4904b1482e63efa09130f2c829d4158615a90eca4ace61002091105808772410fa08989a9cc200411e232d90488854446fb2231906298214c10660b010af88772413c215850bf68312c2c960a530ea987ecc13e60b19042c832926fb308010b36875b473321fb50bda82ed455b2325906298214c57220b01063e877242a6a08990e858754c14e52ad9946c823c265b308f1154c859b43ada0b6d1ccc8836451b315850ec28f7c241b30c63192c8314c2ce608cb04b18238c18fa1f631f2c87e9c490215450eda832942a6a3d810b794f96615621d230bb885a4c3cd60a2b0a834c966180208f10a7882bcc13960ca50aa287e9c156217710f35828ac10d6176b0af58316c45d21ecb0ea9858cc2be21e0910f44e66611e215e10af8820cc2c660c530ea98272c3d963ce8954cc23c446320c530f69820cc1666167305858232c5a3217ed100c857842c9615f10ea985d1413e60ca4918cc212c2fd93d198ba18204a5a3308f10f69820cc1666167305858232c2fda0c4b0b258294c3aa60ad3049987ecc13e62019065285d143e8a15f119348258a40330801047882f142b0a1d850af88258c3b121f7d053a892041442153092f4c5614194939e9852987eca53d31e2b04838204a43d316090b2487c442e4217950e7c8775416463b609174c75b479d309630ec28fd2269d326e111a48e3a64f4228e996c0830aa61d30c010a7885dd476d221689bb4c279c179a1d669db4c9b8415b609db051582cac1856176b0eb58ef8272d317fb11708944262d30bf50b71485a62eea17d505ea87854599126698fb182d0c2f5a08129934c542418fa08991b80877243ea1246984368204a70d31e5305e94a1a614220a889834c300429e215910ec885e4417e21ff1063182bb43ee21e6b04b5875ac16d60a2b0f1582cac3e5608bb0edd82cec2b7609db0bfd8e84415ae0bcd0acb8c4a466e21515058e82e542e9a08cd0b89833b26e530c010a788e4a42b220b970b66827342b2e0ad7157887dc2725334291494c273416cd31298bba89122425309db05ea4f8a66482)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb1b008e5225d870c010a788318c15da1515058e873f42bba08d9049182c8416221f630676858242afa174d04368300c121a29e90a7d4cd0e12c61d6d0bf64f50e18022c0912788e3724a870c630f35823ec53920b71060187dac15d6150d0abe878ac3e560cbb0b0388c0c1199344386018a9942ae138438a7882b6c13b60a2b059585dac3ad616090b68855c2570715690e7e88e72470714f1063185eec3f76087b0515878ac2a560bab0f3582fac11360adb065d823ac180e15710eea85b442a2a150d0b04830441552174d05cc823b457f937038fbb878bc4c060a611e814cc0e2bba2303849187d8a7a070c010fa38225c18de0937048f82c7c3eee163d059e82584700126038fa38225c18de0937048f82c7c3eee081f0b1e85414167a2c5c9801c7ffc187e1ef7055e8587a6ffb0c030aac8566277fb0c0315fec55f43ec533fd84e0832ac15561e2b0a9585b6c15361dd505cc82e5447013efd863182ca4163a0b950e7e880941806157d064c87d8c5c5a08ed1ba44e3f6151a088d0ef18230a41fb0b291664877525efb0b430fb14ddf613a21d1504e0855c43baa0be10f268cdc25afb0c011e8a8b024642a3c85123e885f614561e6b0e9d826ec539227a1047585d242a56092b049d897e43b01247d86008318c1856176b0ffd876045c4229c90e8a8d64412d61dd50f1582e543cf60b1d0594879f412ba0c0305a18f8727d7b0c01165e85b242d0e1737132e82862657b1f710bb885b445b212cbd86008fcf43e4e0cdf04478a3744bba0a189f9ec300429e20c6313ee8238419c20ae10f138761c2f0e323d131e8586c3c360a2b0f1585a6c3ff60c9b1fee498f661620a1905348eb22647b0c630bdd87eec10f60a2b0f15854ac11361e9b06038ff766a2a1f63057e8b7324fbb0c01178e8a37461620a191cee85d7c161e25dd85148e37273bb0c01156e87fdc3d1e0a29160487604660a31051c744ab7618020a6915008243c58120b1d0a948e3766c2a1d80946ec586c2a362589051582cac2e920c2b0bb5875ac5c39335d8615824ac2e560a2b0a9587cac11f60c07053d8d80443893e5d8acd8316c18721778932ec546c4b120b2b0ba485b4468913c5d8f618258a58bb2c09058e4d1763ad61770922ec28ac2c35385d85158316a50bb1d450b18832943b12098517c84de76100208410fc085ce2573b0c03053e8c682473b0aa1046c826ac2a56099a92cec54341199399d860085b043d8217b890cec318c10c61fa30f218eb024d3b1e0510a28f472553b0a390edc4ca7629e20c630fb185c8c168608130436858243e6215710f06823325e3b0adb04ed828ac16560c2b0bb5875ac7a3b2e21170e4b4761856092b0515854ac3cd608eb171085dc27c3b0afd0fb14b876180214f10bb887dc43e620cb10b04833443b012c1d8acb82f3415ad241d84fd8b98472d1281d848c82d62603b0c010a78856442f220bf11b6449fb6119609629df6c7414143232211a7c8546a7bdb15510a844b7b6177a0a15059a497b618021e210a908236263db0a2b0bdd487b66dc236009f76cdb8413f52eed851582b6a6ddb0c5304658b62275db09f70ae48553a65db2d89040e48bb618c609430b218e40269db14f1107687a342e121d090ab2483b629e20b090644855926edb0c63043187e8c4cc216430589821ec3ec6356d8a958301a4adb0ba7056c8769a52db0c670fb38813242db09fb05fd828ac16560c2b0bdd8e6b254db1d03058187c0c2b1e0bcf0ba787c3c2a8a1ef90b42879e416722fad8a798314c2ee527ad84788594c3ca60a330565857c412c61e8505a28bab2735b151b11644a6b611e2083305998e7542be12ead84298594c18a61e53057982b2c449922ad8ebe8300c11f61cfb0515854ac185617bb048d88b227e5b0c5d0b544bcb618021fbb053d878ac3e561e9b0b958c4b43b012d2d85d582fac11360c1112a64a4b664921cfa9896c30043eb217210bac4b8b610d6169b0b8887d62745b0c010bdd829ec14561f2b0f3585cac2ee21f71045888fc2605b09c1058682a227f9b0cb305598314c14a615730fb98cf3610720b3891e6c329418a60af296e6c27143eb135cd861187d8a4b9b1e530b594e7362dc60c4b05298572a439b1ffb0603828ac2a5609fb043d88f12559b30a5058e4cb3612c622cd99488212a799b1f390bb987dcc18a60a53046585bcc449920cd857a82a327e9b2cc5058e4bd3639fa1f689ba6c2df429fa0c029da6c26a42a8a314c99a6c300c29fa0b1d04a182c5412b9254d84cc8766418ba0aa898a6c5a142b9216e91726c32cc2d660c530f298232c3de6224d96c483292789b1f73052982aca689b1fff057387e4c18ce304d8b83881366a1a28c516c68b88419ce08eb0575854ac3e56087b15824b63619ce298c9ac6c5eec7b620a2b16584a63674e2302898c6c32f42b4d218d8a7885dc43ee208b10b9885b44401216089946c30043cd61d6b051582cac1856151b185882864411b16690f348e1225e1b0b050f028233a4e1b360104814ec362a56087a9586c53c418c61f0506428c3e25a1b2d810bdd4d43618c6088314628218a521b080104788214c10660b330459859cc1616094b046587f2c7eea0c4b0b258294c3aa61fb30485827cc6dea15f10ac28f3d412c61d6d0fa287df412260ca5053a8796416ba16210fdc87ea41602087d123a4dbd616da17451cea893d412c61d851e7ac31f411321d9d059a493d63efa0913053a87964171a33d49fbac207476ea33b50f3685fb276eb08f10bf682db43ada15f104b18ab6418fa32750aa98542c166a1df50afa854242dc61d330ea985f2a64eb153305e58c5a42a112c7584fc855141949247584008772411320c7305398554c3aa615330e8585424576b1e41059a4ced64d6a0bc50fa28258c18fa2f35059a886d4133a16e290dac2f2c2aa60c730ece822624d6b08f115ea857c42b0a17ed0eb68258c18fa26351e9a8294c2f16082d119a8bcd62a161d0b0aa98754c17960a7311c448cd62bca0b349e9ac2b4c1266) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1b048d8e46c3c56152b064d87d6c573715990eac8559247371731047c4f66e2c36089b047d828642b32321b1a65854641256152b0b8d4da6e18c60c2b0495828ac2a5608fb06038a4041805349b8b8d85462493708fb0e7d828ac2a560c2b0bb5855ac699631c8938dc5eb47a313b1b8615824ac1456152b044d8acac2e36361a928dca3741431391b8b0d8786c14561e2b058d8326c6c3715190acc4986e3afa177504814a86e145a3c14990dc586c113637fd0ff44b06e3a060b0304d14906e2bca0b549c0dc2c74503717bb043d828ac2a5608fb06038d8042c053beb8acd8316c39f20af90602830e25bd715750ab34d7ae6f96085292f5c53c42ed6386318f5c300418560b1b0b4d8dbae3b02091918964ebae1636169b048c87d6245d7174104cc4f3ae44d60c009675c7e242d2534eb861882c0249d70b1b0b4d8a07251d7159b062d830e43ef13f6b8b04859143ec5376b8662855924ed70cb30f598314c2aa60853041985f4c5cd5356b8f4287b842a11396b8b0487d8c104608ed0b494f9ae10721d389735c21c463e61fb09335c300411f214f90662889ae2a4217689e35c75d46d952c6b8fc2877442f71246b90e582d2a70d717711f628ba0260d71e6d04ca85e327f571e6b04758301c12e236010fb185cc42d8a16090fc28e4aa6b5717bb053d828ac3e563dd498d5c318c2b7a1dbd05014baae560234e89b55c30ac1256172b0515854ac3e5608fb0603829ec460124ab946e830627157081d1455c292c3ca61ff31a954fcae3ffe2f2b8509823f26e5708f104198232c7f212b2b8bcd89f2c3e8617b89e95c917418552d2b8b62855926a5715e505ee82d52725717bb043d828ac2a560b5b04758d8ae5c4215649315c200413ca2691040e87d94106a084b1a15c314c1815242b8ffd8581c14561f2b0f3582bac5c421d709be5c314c539527cb8b0d85e6c3fd215b90534821a4163a0a39063d82cac173529cb84258207263971ff310e5c794c7d970a4b040e4bb2e3e823e0a9b65c25d43fdd26cb9a858316a75970c0105a087d043d1922cb8f3387b3416cd2ccb841a858d269970c0104b08c64a71971fdd1ff94a32e160a08629865c318c160a26409fa5ccf241856092b0b95828ac2a561f2b047d8301c14f6360114408fa2c3c063769066a8ac2a7c97092b1725cd5b46c01364b902582074184a09250f928b6245d5a08cb0f658314c3aa615d30b198b62a4097084b1dc58292a5f1709fb0603829ec43153b8b86298794c10a6083305e98b62e100208f1043887ec414a21e511b794862e3a0a37089f45ccf24160a0c2b049585cac73820a2b0a9587cac13f60c07053d8a2ca711717bb043d828ac2a5609fb0603886726e171f9d058e49c2e67920b051f284ac2e41e608fb0515830ac67912d0b845d8d42e145609fa9285c559c12ea09669485c23b415fa27c89085c5a142e313e0b860085d0416820aed04828750c10c615fb0f1587e6c167615bb0bdc8958460171e8d0fc2829b27fe71fc90ef44bfce3f922bf30b74821e410712bf38fe482ce4113a1de89ef9c23c411a20909059a82674193a1da298f9c200411e2165106288dbce160217d10af84ebce2fba1de89579c33143d8a1609051c877443b7134f384008332476a538f38af482a742dd130f38468821c241e70c63057682d842cc233c90615858ac12561d2b0b95828ac3c56152b059587cac3cd61e5b05ad874ec13761d7b057d827ec18d60a1b0f4d832ec2af61d07047585c6c180e153b053d8b8846c0228810f01879d411aa30b3057a8a2cc79661f6304e28eacc14da16d1107682a343c0a1f9d04614eace3e1a088d0fce8574411853cb3863182f8c2bc61f0c9259c260c130a16e29459c2c146e1130b38a788318c59a61f6306098271446a629530b7c82814160a2ae304918dd242bba166d047687aa42c121e0913e985c943e4a16250bf68212c18960c5305298232c2b960867047385d9c12ce16e7185c8279a4fa7176704788fb4c12920867058382a9c2b4e17a70af8820cc18a621d386598f34a7da709e70ad385e9c3b2617ed05258794c2d663cd38fe485ba259a714f10631829f417c615e30abe82c743d1a09190b688e18c63c53b538400823242dd216d691a9c53c43c0a15d10ab2875c43f0a2d9094a9c55946ca61f9d0f3e8d3b43c893653858e82df4153231e29529c318c3b7a091f0bba8cf2460a60a029229c7d8c163a28539d868301a60a708fb1029c28ac18553f938ea08be4e3ae209210ec049e4e186a15b49dc9c300418c615210f10897b416b20afd048c829143ec529938f06856d263270a610ec04864e18c6176b0ffd8b88453921f630ab5827142a561f5b0ab24b24e3e5616069a49c23ec29f61cfb0515878ac2a56176b0f75855ac5a2527139d808318c2cfa0c03057e899a27a27085515c14b44e29e209d11b0987cc42c1217e10fd682a227c270a2b0bdd8e5226c270b710632855c274270c630ade876f42ebe169f189485dd43db6326505014a04e3a2a09d10eea85f542ae23ce317b887934151a088d04368230a7bc708d90bac85c4412321f310f3e8d10a63c714f10bac87d643dba1711062487cc419992ae399ae87da445c709190bac4f38e29e209d10ab88793466e20a8d0446859741112302c97b1c3004642a217d0600853c418c60c2b0bb587fec3b022e2114e48745413a2359104b5855ac3baa1e2b0a9582e5416761f5b058e8ae7415fa2c610fb14e18e3d8a16089431c318c15da1e6b0ebd823ec4a860b7114e485dc418060b7d0a8687dac169215630f15832ec17760ced0ba64fa8e18c60adb0b6d8276c5e3a0a2b0f1582cac18ca0a650b5287694140a0c2b043585dac2bd60c1b058d85a6c117617bb0b7d87fec2a0e0cab0483875ac6446179506588e10c16222b83167082c743ec60a7d194e4c88e180214f10ec08745413a215710f9885c442c1227c3048c8fbf417c209c093e1c2d645e9a2e2c95e1cc4a415b62f1d0515829942f76208492e1c54145e3939c3856d828ac2f76) (ReplayFast.packedGroup 6 0x158b18fb857c24bef152b0efd4e7de192a1e6d0bc64c7de1062302690fbc2c9475ed3ef78bfc8addc75ee37cb1dbb4ebde5b1208cb062989dda45ef152d05b34f3de3fba2cf785f282d5269ef28091df5493de10c60c8d0afd878ac167520f786738bdda7eef15d905d34bdde3ace227704b349dde3fba20d69dbbc232c65d92b7784008212c14960c530f298214c2d661ff30fee82d5478ee1de904a082c026cef33b70fee8c6dc406d2a7784f285fd264ef15c91085489de160a37d69e3bc20042d661ff30af4858843aa92877847d873ec1456152b0ffd877ec4f6f152d10484eede11ce2bb79f9b8559a676f1fdd18db8cbb45d6e08cb0ef28314c17e60b5498dbc292c3ca61ff3120d4bade100232ed046582b2c18a61e53065982fcc2ca60b01040082d543aaa16210ece827a27e6f2637101b8a4dc65da0801046582b2c18a61e5305f98594c16021fdd189d4a4de65da08cb062982fcc3fba36378ff282d524c6f080104258292c18a61e53042987fcc3fba0b550eaa85a54606f1fe50580480de11e20aad0ef64bf5e2a1215f09bebc5cb45dad27d78f968875c67920c2b049585cac1456152b0f95827ec180e0a7b16d34875e44ce24669f6bc23d42f192ed79be38e85c3c0629571e244ab5e3e5a2b56996bc2cb4679217d49e6bcf84c15b52cd78b958b80468ad24d78fd8821c41842164105804835e19660bf30ef48767416a9275784258c55c14952b5799e488b9a66af1e230fd189c2c48392d579d0b8df1c3c06230114abcfbb46ed9315786298794c10a60bd31d2b4d95e2b520b00932bc7cb413cd3a578400821c43f621e5115244f15e41123d96962bc29442be134578615824ac1456152b047d8301c78913f9794938cec414561ffb1e24873ec2a56091b1ecbcc2c4404e0a189acbc300411f614fb0e7d828ac3c56152b061585fac123633c918588286472b62897058e85aa413ba1ec10aea4a25e18021e150a948cb9c2ba92f179046830026e2f0975138bc79b43bd93b178600823ec39f60a2b0a95830ac2f761edb0bea82f543c2a0915058e87e543b013617978e8f2124c2f1707150b4e85e59ce0c62950bc5a9c679132178481823ec39f63f510515854ac50361ffb0efd8b69a402f165d05544ff9e136e1fb717268d3ca4fcf0c2b0b958ff6c14561f2b047d827ec14f61e0304318fb9c3f4531e78f018240c7dcf08dd1b854bb9e3da215b89b73c300461620a190f148cb9e19421d809173c318c56ce2ce78bdd821ec1456152b047d827ec180e3f678f018240c10c61fa30af18c50256cf39a7051587fec42ce1dfb05fd854ac16561cfb04ed88cc242cf08630fd18c88474ce292d0f014e99e2faa36a705ea4c99e6f4e0c009133c30042f76087b10588c8c248cf0c011cd3828ac2ed61ffb17108b69c6f4f0bfb0bfd8fb4416561f2b04ed82dac61a12da786318218c754e1fa29cd3c2b6c13f617d505ea8218c3f4636a7852e85b7416393aa78aa18790c6ac132a78ae48ed343c321f1d10854d29e3ffe0ae69253c200410e21fb10b288d3aa414f08010af4877a4175217c905804ec9e160a2b279d138d132664f0c010b0d82b6c183217d505ea8328474912927861585cac14561f2b053d8cec26c4f08fb10298a89a744f230919e44a89e11f61cfb0515854ac2f761edb14134909e5cd617a69c13c20c43f6128279b2483002604f156d04264809e18021e2904948f2226f8f39c11cc28fd4450352bc78e9688732678f1ffb0603828ac2a5608fb043d8e304120529c79e6382b2a638f0c1b045d8541c6d8d2ec784288a9226d8f08ed0f588ec52758f1e030b0185e7416f922c7857e85d62798f1e531663c5acc698f0bc90ef44931e180214f105c88285c3c2e0c0512ad8dd1e17d6179b065485ee2568f166114844cd1e748e0bed18a38568c2c260963156c88f34119531478aa582d2c18a61e531b9587bcc4bd13a4784788212c2c960c530ea9820cc13e6244792f4857c2708f08f10ac482314659a0bec9fc3ceb943f352f8784be8204a6f0f36fb0b738200411e2318705488264452761d4b052987a2c2b06080c98c3c200411e2210704808580415e2293b0aa58752c1696174b0fa58314c14a61e530aa98754c19160ad30f458292c3d661fd30ef48560c17da1fc90ece828342fea17510a7a856343f612107850e8981c18a6154b149d4981e10a60c8b04658a4ec10021d4b05a585d2c14a61e530aa987a2c14961eb3040582fb43bd215e912fd82c042f5216210ece8555476f525fb84008590412821ff50506853d43d0637809b7dc7edc69e60cb30b5987acc18a61e530aa98232c1496174b0ad18768c3d0623da9fbdc76741052377b8aaa8588416013b7b98dd8a4ec1696174b0f298554c14961eb30ef4857a4103a08010fff8552c3a960b4b06298294c3ca60853060582c2c1916158b0f2587a2c11161fd505ba8560c3b3a08290bfa82c0429ea08210ad48588418421e6d0b3a8bcac149931bb84788a4ec2a961d4b0ba587d2c48d60c5305298554c3aa609750429820cc18160ad3048587a2c3d661fd316c5820d43bd21fc90ac1876743d3a08290506874d4727709090ba84a4ee2b061da2989dc5a543aa9213b9cf482aca7c77176b10e88d8ee11d60aeb0a9587cac10f61607141d4f0ee2c0e3c48961dc75d41039343b8a7885dac5d023bea941dcac047891303b858d85a6c45c53fdb861585cac14561f2b047d829ec5602090291edc258c2c260bec96edc768c44b61de892edc560c3b46154b0fa58314c3aa6085304198eb6a4db72adb04784eb6e3fa62d8a956dc20cc7f4222db846587f2c122609629a6dc2b2c16021e530b294a36e3b4e1ed90ad34836e3bb617db051582cac11f60a0713864ad6e2d8a1f6299adc318c11060c830edc4b56e14561ddb061a4956e70ba14f89cadc82244591295b8baf8a94c165a3a129f2dc2cb43acd2e5b8603854ac125633c912688bf4264b71da105804896e45221eb29e2dc5f343ccd2c5b8fb38d80268b72e211a6588ab41432)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72c18481883dc177a0899193b85784499e1e18a660c569c2e0e17d91d0b8df1c12061e031bb6827ec2bf60bfb0515878ac16561ffb0bf58546c69963bed1eb88fcb28e83084b1bcf8292ab6834b410b508c13296834341181f8799aa6832bb1063158d063cea32eca1a0c5c1c6792204caea0c59943ae16d418400823c418c61fff1fef8b0fc14aa4f010af8820cc18660a3306298294c3ca615d306598212c13a616530fd88d8bc687e0bd126808b0bc14020b810b20874c477fe16e904c687aa42e3a1f1d044e99604d7021d570b7782cfc169e1dcf15e38750c10c609fb051585eec163a16231a7b82fb42d8a31811d375ae0618c675812ac0856f43b7a1d4f04018750c39f625f704315d6063cea081caac0d2204e30165818a788318c135a1dad04a78750c49ed7181b44090604150a2baea0c0c318ca9023a171be382c743c0609030a7e8ddb411ba09fb0afd828ac3c561e3b0ffd82cec45da1f63126382f8c15ea0c8caa40c7a942d4e17a70fd38750c5add688185ec8b55a91030c01067282b943f1e1ed50ea18276c69f20862a780c20042e8a5d010b2889dac60be0985049c88f242dd215a9058089ebc10a57d0185ec8769aba034d012c808d29a9a0314f1063187c14190a0b8f0ea18bde2b20308f13f008314c2ba6084b0fd88262417d97e018400823c410a609b30b398302c1616094b046587f2c747e0b810f2085904148220bf05e8826243d1208311f7f8effcd002177d12bf960062eea0966b400c59645b7e161906528b9342de61de90f8e8294c3f6608989dffc318c11060c83048e87d3c437e08631bef85e142bf60ca90f1585faa7dff337f06528b9342de609f30ef48294c3aa61fb30b2587c7411321fed0b0c879d42cb2177d1d5f8a9fc111e1f4f0bc2886fa66ff0a8510df8b6fc2efa397f12bfceafc54fd397f8f3a87fb42ace0c4b127a8294c12c6090b057182cd254ff1f6706008e2fc3d4a16670b8385a9c2f4e0b670fd3887345c12219d0f118760417f634f70bca82cac2a42212896dfc79642cb21da90b0c82f0c3b0a26da90dfc318c11061f4f19ad89de410c53abf8631856f43dbe15cf04018788c39f625f70fd14e2fe3c0631610eb78df1a417f1fb10ee982f4c2fa60a530f298554c1216088b052587acc3bd21f1d1f1f8cbb412ea08350e9a4f8fe3ffe0bed040e82db416e93a3f84008234416020ad30be88cfda587f203f0f334d0fe100216510580856a443a5303f96f58da3a407f2deb1f7b4ff7e1352154515ef4df7e3a86086313bc82ee257bf0801176f8314c19a615d3065982bcc10e216e90652824e42c8208d0976fc23c4106615730a79857c43fa237150fec89dac7b3e1e390b744e37e160a2ad6946fc200410a20b010ad48e3ca5ebf09750ab34dd7e3e56165a93afc2d2c56bd3b5f92358ad7e2fba1da299afc24ac5c9636aa9eafca3a4504d2d5f86008d68429e1255f8eba8d9da72bf1d85063e85b8a62bf09a1192d4857e2d0609630b09857b26cbf08530b298314c3ca6084b0aa582b2c731d2c5f8bee8b31a68bf16d105444917e2ba22f4e9c2fc7fa411721778982fc32945d5a0af30f798de7e18a61e53041982f4c5cd5339f8ba0832a2473f097d11574f67e2a8a2d1e96cfc28ac2a56161b04958d32c1831319f948f8fe5a433f15f905fc85f3c69121f4e934fc2d2c513e1e530aa48af22453f154516f78c07c169637910f298af22513f08f10aa582d2c18a61e53041987bcc6f222060958fc53c418c60a930524877125a3f0ca5175687bcc70d224a6948fc58f46c3d311f85ee8b7ba423f1603048187d746c3f0b3d058e4987e19661eb306298554c1196174b160fc768c2b46241f8f618e07e2d060962940fc5dac2c11301f84198807e18a6154b16f74bfbe10ce0b07055385d9c14ce1ea7197748fbe3f9e0b6f1bc84b7be3b061da29af7c200411e20a910f4887f9c182e15c90ef48f1343a7126ef8f5e826f4435e1d0e9977cde4410660a3306298794c19660bf30b2987f743bd23caf0af44bdbe2e8217b89bb7ce73417d9276f8eb4873e276df08011d37885bc12c615511a6d4b5be3d52171d1ba3828ac2f7638c51df5485be1002326f04b685b8469b609629d37cd6bc11e12a6f9fd7823c264df08f104b6855b412c608cb0f658314c3aa61e330b198bf5a7f5f08330599876242be127af86298212c17d92baf84788212c13960bed0b718d6be12da156d1ef84e6be2be2156d05f64c6be3f2609e690d7c553c75da3277109d877a24d5f15190b0487c6c16560cea9157c21144e353caf9fbd82002595f15d10fc98750c2e5a0a8d0e9d82cec2e761f3b0515878ac16561f2b0acd825ac2bf6081b042d875c42f460ca905dc82de414713e2f8fee8b31a5c5f168506524d8be2ba60cb30af48ba3c3bd1322f8ab2876e43af20a389617c334c2ba630f29217c318c2cfa097d12294c0be11e215c90b428ed34499e1cf10fee8af3e11e22cc71a638e53c3ca60cb305598ff3410e60c5305298338c113215730fb9824247cd52acf8a7885dac2b360c5b0b04830e4473524cf847887f74598e34c70f298d53a7e9f3b4d0fd34bd3e5c4209709ba7c54ac2e3609189da7c286c14b63ceb0bbc48d3e698e168517264b53e2b0a15089aa7c28cc7f422e4c9ca7c23c4598e29c70f298258c14661ef30fa28911a749f0801041e8863c4f1e1de90af48567410521da30aa585d2c18a6155304298202c6ef5278f865985acc3d660c530f298554c11960a4b0ba58e63e3b4615a30b4188f6a431f1d9d04ce8b76a5d1f24d704004da3e154e228e9347cb0ec13ca3b8106254ca3e5a161fa29147c2004561e0b650bb282dbc29de1eef0f2a82fcc3fe62f0f86298794c11963b0f85258cbb2561f1ea71bfb4cc3e180214f10b968750c2ba22e090431827ec2bf617fb0515878ac3e56176b0f1d87e6c16760b6b1710875c42e620ab104588582415ea1d810fc28e674151937f78b738eeda4fef3df704784efde58762c91153b4cfde14a61dd30fd84f7de1066) (ReplayFast.packedGroup 6 0xc190b0d8786c1236151b0515878ac2a560b2b061585dac3c7617bb065587bac16761f5b0b1d873ec3ad62e2110c682cb42c5a0af53e7885594eee26d71058e824a42a523ac51f2e5f3c6180214f1063182bb4154a16c5056287d8c2c12086d0b688bd3c151208b10ec085f841982168d0af187dd4423d77718ab29b5c4163a5b71122f8f972b6e30c010a7885cc411620a710b04876043e12171504e05b5c629e20c632cb88f97451d617310a918fdaab2e30c63042287e143ec615231a1d585c6180214f106318586c12360a2b0a95821ac2d360c5b0bdd87d6c39f60b1d0e7e8300ca0e208d90abe82a643ec615650a9182e2439f20b210b885e1c62ba62f0f05e95a1c62e5a49b0a438c7ec495620870a838c21a4198a1758a038c774415117fb18f33877343d9a17cd2ad887e4c6c020bdf056f8301c642a152b04958d32aa763733131d8d5cc4ea6217a52058576c614f62c0926d8c7cac2e5634caaad8de6c412be78a1056f5e6c6936209e6acd8c318414020860a4d8dccc4689971b196048a3746c2a22c8a0d8d5cc4ea617eb18b968d132bd631ee11ef65bac62f7a17830b715dac61386306aab58c5b346e2d66b18b668dc5c59957ab19d79856744ebd6ab18af08b53a9563080104788e09c5d8e15f0a158c54b45c397cb19c95962c456c21ffb0b03828ac3e560b5b05758d8aab16309fb0efd828ac2a56176b0fad8d8aa816309a517108e4ac6d096f31843187e8c2a8624c0ab98c79ac16d60a2b0f9585eec3ff617fb10485ccc669960c2b049585cac1456152b0f95823ec5f1575319cb485dc419622c111f8888242b2630c0105a085d043ae215b90558828e282631dcd0f6685c1cd4616e318f1182ac411f176319e0a89384689a0bfb0595876ac2ec16a318bb39c8c294630cbd2c905c8c6b9424b110eee854f4187a0b1d0bdd87eec10f60c7b053d828ac3c56152b059587cac3cd616eb05f58226c2f360b5b051d874ec3af608fb04fd8781c14361e9b0ead832ec3a0e08eb0b8d8301c1736153b0b958759c29e20c6317108b024bd2215192e2882a14154a6cd1061c99b4451b60a45062287d8c2c12565105b359b462b4e62d12e6887cdc2bae3fe73d888551417ad62d18efc96e44f622164eae68d554491a16cd186008750c2ba223530eb882bd412420a8d0fa08760291a30c3927a88583c2d1e156f0bc79ec44769a0acea7a8d2d442c9e0c8f04079ec44698e1d8f0aa28b93296a30ba72528830942a8a174526a88543cf6220c0ea6a8c5724579e24ceaaa8c53c418c6178505228311418721f630b04959442ade098f0b27929442a8a1ecf0b988ed3aaca30823047687cc42f461d710e8687d3294a3080117568b9343bd215e90be48d95ab8a3156504a297644f32228db3ec88569c29e20c63057691e442c1216d10eb896c441562086d0fd68771416fa0c930fba8580a8f230ac525c896e4613f21df90ec752e46c7220c8f11a787fdac72317a71fa78769afb237591057b576463a8615d1191785e8aeb23164f0efc9e644469e150ebcc8c300498421d810554824842b321d710ebe85b445a595e918a788318c9522156504e287b143ec61609043685b44b6214a918600853c418c60aa51dc98760416821f410eb89824415ea0a8d044682e8c3bc620ed0fb18582415fa2ceab048c53c418c662610f9882ac4123216090fb4859148e2322c70fb15ec4615623b4ead88c30047f260a88a588d8c443ace3c1505b358c4616ce368517108a1dcbac257611048827ec2bf61dfb0bfd8e5a414561e2b0a9587cac1636159b0eed822ec2ef615070bd587bac2fd60c9b0fcd8256c10760b3b0f3d8241c3eb6163b05b585464186a54113d508759aa82314f1063182bb43ace7e210fba92b84c3c20aa536f08300c45da7de119a687d8c2dfa17ad0b228288c19ba3acb0b04820443e6215b50466854343ae17de1860085d043e516de1863194d042fc608b50b3e87cd42da21f63058e875c4111a164d1ba45878629e20c630ab296b843ec60c930ae28300c2c1208b5065a8d17ab5c317ad0b218be1a95c30c630ebe8300ca9c215650acc9308419260aa90f0e85bf2a9c314f1063182914188a1f630b048208c112614fd19a687cc4163a16990f2e87d3453261d70abb0c7fec100e0a2b0f15827ec3ef608630fd18c79c1446082315608b412bac365610ffd828ac13f624e10eb359586412209fb0afd877ec14561e2b0a95821ac1636169b0eed8541c2fd6083b0f3d8241c3eb6163b0eb382bb4fc4262610fba82464e74162618a788318cf0c20aa504e287b143ec616090b21855f448d178618a788318c2aca0c4505228582452161f62a030c318c3a8657a10ab291e84108a3e1cabd0c53c4154a2af2a3d0c53c418c615650fc28211472d573a186008318ce3421efd117689c4c39fa0afd058e87d8c162a08450bd6825744f2608c10f945c68618c60c030b3e825f4163a1f630511827142d263aeb1896823b42e217aa18ea188d4c2ba2330f05528aa72a54309f90efc87e9c661e17a6ae50c32f4f1426f20a650c300418320a190534831a4709178a1a7909c282b14308630fd187b74559170a19d0b8da1450ee2e210f0188d44ea416f21ac908257a9e437321043d829ec2a561f2b047585cac5c4234cb1ac65cc866d0a287717109d4841856235105158ab04180575219a658b87472d21e6b1b7089edab2432e091a658d13292430a530b855c4863cda0c950ff68da0418e97e21a01087d9c18ce50210bd38e85c5dae2af10ea18c85c10c609fb051585dac1802344d171085744e0422f92a610c30043a8222eaaa10c5e543b01642192af87c943fba31b7040e5a0863ae608f319e65c0865d960c00a810c58e43ece67c0a010c30ac2e560a2b0f95823ec13f60a7b156259f06d1022e090b5390d0499820ce90efc8219c160e0aa7047385d9c2dce1ea70f338769c51b616850ae4907046f22344d051985a843ca63e2ea0e0d6d04459631611a2685a847c5e1e530ed9821cc15962d8939608c0bc7eed)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc071215828ac2a560cb10f3585e6c12561d9b2c98876028bb30c2504928b6245c9a2ead04658314c17e61fdd0ef4857a4795e1eed3b6cc20a410020b010b108767412a95ad985e68de1ad5b315cd243852b6614a26ab0b96cc79d4cad20a3530c4891acaf1254d9052a8599cda5154d98f338269c3d4e16672c6cc20042ace081d04258312c1496164b06298294c3ca61d53041982ccc1916158b046582b4c1266090b0f458572c17a609f334f4953242b4e17d9055e9b06416c21505374c85bd452764659049682d9cd8521e83040a87c74141a4e5992598ed24acb30b35052085d428cb37ca93bcc9286414320c193c2c85e9c7b2e09290f14830ac163a0a2b04ee8236c15b61f150eea5e166100208f1301482d443aa20b010af8878442e3a285d058e879a43f4d77998fc89966414560c2b0bb58b884e73260290bd35ce66180214f11ecb82b443da2151b0b048760416560b311a2e596661802161b046d82b6c14320c190560980a42f4e0929058e87c54ca316e9986008759c11ea0b2d2ed88f454dc3217a73d8c87e4413a216d1384c828ac2c3624f11ea1876045abe0b67168e879b417a2173104268570c3f4d709984008300411e214f1061585dac3b0216090ae085a241602356b0af85ec6618024a19050c8306449e245190515830ac18364ca1178b8760411d21ec1328cc27743ba945198f35874ec13761f71171085d24169208eb16af854ac127625f8b70cc574494323d970615824ac1456152b0f35823acb8314a198b0d8546c14560b2b0bb5875acb8332e210fb85b0668d12204b23a0821c48f1216050eb387e443b4e1785061490fa441120a190b0d8786c14561e2b0acd87fecbbd21f9b1b00856e42f720a390fa18331410d26170a1f4c20048bd23b1aaef4c2004185617bb10448f65c723645e985de8f7cc14822decb4f4c279c3f2608bd34b491a24409608712d74824143ace1f910bec8fddc3a5a55690ad356ba68d12204b2438821c43f6209050eb382d9c3f220bd10e9688c243a862a1b37988da1413f615fb0efd82fec14561e2b0a9582cac2b361ffb0a8387e6c3eb6151b1e2b8569caad20ba7203095e842f4a62c90edc82724147216e90f1187aa469ed5569946f9b502cad316672cb482954da515969ac008799ad2d374690f32821942fb21ffd0ad38259c134e61892bc48279cfa02081d0f96974a4698e0c4b05258294c3ca61f5305698242c3d165f29321485ba2e8d3096730c495e24134e6869045e8279ad0d309e7040e87e4c160a1f2d06258292c2c960a530f298754c3ea60ad3048587a2c13e65d2930548569c16c26ca9050c8c2c4f9524ea9058e829a43cd21edd05d387e9c3f46154504fd885b4194a0a2b0ed385a1418563d970bd353aa61802165d0a9487974519609fb05fd828ac16560c2b04ed8760419421dd4be54c21ec4812358cb654c586c1236151b0515854ac165617bb0ffd873ec17f6322118658300ac15338f32f94990a43bd15f298400823c415d2089d040a87c74141a0b3504848290416021de10ba882ea42d0a6820be94c9c2cc7615d2995938759ada531ea70f339d524576e15a70a829d8a417ba156728948d97cdc51512985f987fcc82530c530f298292ca7916e298eaa85a54fa917629a1148269c635e156704f382074ce920a4b05b38794cc4530c951e84508a6197a09e6be14c2054113a17f4b614c258c2d86158304d1550a6d0e21d66b214c205411e21fc90414856743d3a0a0d1c9d82cd2c0530815062182832ff932c5120a48b3dadf93089d1dfb53f2612d230b0bbe4c2f74453d57c9840f858b4183d47c98fb1825f410055bc98ffa85fd417061750b9e4c2c14f19153c98aba8eddac79316c304b150f263b4615a30f418f172db931e831d375372610a60c530aa585f74527545c985288b53af39317dd1b2f5672614ca36010ffd8301c1456152b04958cc9afd93085304a98bab418a61553065985dcc16e62ff2bd64d732418015ac985d38769c11ce1fa71da685e9ac593388b37988750c9f115cc985ea85f542f2a2548ba64c2cb4625154c98ffc9eac2c993261f1ff9513262fba301ebc64ce37c3e5a27e6b464c585465ad48c99ad58c67ae193261b047d873ec1456152b0bdd8246c72b54f4984e48bc5c3d522a6cb3a4c54b4a7614749861485e147b360a2b061585dac68b553498f8885922c6931f7305298752afa930801058082f746c6d4d49865e9a1c2ea9308e72aa4cd29c2fb208670533965263d4e2bb70ad35252658a23cf6b8a4c54b483615149850c8809c183141498f8e898aafc930c6305168a082dc93080118e58fb2c16aa1d550f2987a542ca63036b524c79a416394a498478820cc6b0229acb124cce7c18014249863185eec10f60a2b0a95823ec180e34810481511261066163306298754c10961ecb16c487fb2c093161b18a48246aff131785061485662df13368f0ad353e262bf63b790bdc55e2619662f0f0b5951e261002081d04258312c14960c5305298794c10660ad3048582f4c5cd60871043e8f7cc13c22bb4bcc4c31f4130616e2b4c4c200416023df328c4c2f042f61618984298594cfd130c530f298212c159632ecbb44c335c192e7c890f8b51a2610960a4b06298794c10660bd3121354a26114e174704639f2263b2638aaae44c7b14162224eaa644c30043ed608eb0675878ac2a560b2b0f4d824ac3e3636eaa844c21ec6e9e2f2ca044c7eac13d62868af84c7d0c2e860b7ca784c568c113a09a2ab84c24fc406e0a1f145582a7ab61338ab064b5ac26a6121ffb16cf8301aa61314f1063198fc416c234cb0530825841856162b0495874ac14561e2b0a9582cac175616eb05f58586c16b60a3b0e9d823ec3c0e0a5b0fbd823ac1736153b0ff48b884a0120aa5066285b14158a1f630b04821b42da20a89340482844473e22a50b545a02615da335f0ff087dd2a013156527f899fc462021e9905228da6a9fe314f10fc28ba0470bd67f1861c85aa42ef2165d0f2e879c415620c71106658fc61802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca70fd79f892ac2b1f670633968528c2b172f0ee68c0fab42b1fff05738339c2cce09a7360a58856fe8a6e30a10acb7ac3fd97c15993b8c0bc3c316c15b9f2879d43dce09e70fc982c142d4e5be5052a8aedc3b9a0acd351c859943d4a15d911658759c2e0e5ac9251c8788c15625d38adf2dfd943cce170737d25cf963dce16a70b83963945bd67ec93fb282004f1ca1e650432857647eee1e6704f396b24769a15670f968cd5cba520b670b66879b4ac4a6ce50b74856a416020c430f8e82d44d042376f1e668794c3e8a0acb04b15b39619662e4d1fe68314c3e8a084313f65e39681ca1e66ac72c559cfaca7f652072879944cae6e64a072d799413cd7f6586128b6245c9a08cb056585b2c3bd20c530f298554c2f6617730eb982ecc57e632a7041c5f596b2ca1e671f9b82b343b9a09e70eb387e4c160a7e20acb2c799410ca1e6704f396524159a1dcd28108759abccb1f9339e45b99698ca1d190b4285724e8ca08650aec8fddc13ce3b4d2e9485bd4a74a3ecb0f298b31c113a6820a632df404e8cb73c904f35519611e20cb317268314c3d0a08331ac08a752e0cb1e850af85419614ca0965172d8d802ff4b1e750b539be96f34a1e65043282f642bb20ce7396c82b34e5b25da529d25ce964e167148a9d2d6b246ed21d6719ab9c292bb4b15673e808fddc769a45a530528279a8b4b17dd25525e69619ce5969396c82b34f54a44a4a8d2c22ac3cd61d3b04dd8ddf2bd4b0c630615824ac1456152b047d8301c77f97aa58bee91b12b54b0b1d0e7e8a18a954b16850ae48b31c3bd21e531fe68292c1596098319a15d29618c60ab120525929612a2356aa252c279c3f260b052e949f4a4e14b16cd05b354296160a7d28b052c7e4c764d40a5978a875c43ec60a45211c53c9618c63d15190a8b024620a218d1c90879ac12d6156b0515878ac2a560b1b0acd8316c2ef61f5b0e7d854645e2a1f630522855f4454a4b38b892ccd7c67922c091e8a8a09afc4b1ddd0e9e822f4f44a462504f3558963bd20c431fe651896b5b23e5abd12c7b9c180214f106319c0942b221d910bc88255c15ae2b012d6c85eec2b2e0a2b0f35874ec15f63613056a8e3f2e04b0ce730125409612ea7ac4b012cac042f76087b053d828ac2a561f2b0f3585bac15b608eb0b95967143a060b030f5f87a8c5c4233c938e28552c2e960bcf06298554c10a61eb3105356716c38a09e72d6c8759ae38b14f105028e1aac38b2e2119e48b0243b4a0a05366293314f18a09672362c559cf58b3ff3065982acc2d660c5305298794c119615cb052596d12d98b44c52662c279c3f4e0b6704e699322898b250b3c62c5dd41802161516899508413a950c596f58dfdac18b24e114299f922fe8b26cb0fd157d163cda0becb7a2c318c2d361ffb238855d16135215111aea51d163a860905043156d162fda1d6d04b1826143f0663458bde85b8a868b1d83059c5f51611e20b6d0eb68f7c29a8b081d1f658212c18961e5306298294c2ea616d305458232c1266090b0ae5823d4a48a4f09040085b0c888a09630ed185ef4193a0b350bc09a622a48b6c4513fb85b0c12c609851fa45b11610020c510bd88d5ac17821fa0a222c5b0c703d78458ab28318c2f7215b90ba18ad6c14716045849e87cf416397f858e9e85ff413fa1dfd051e8e06aaf0b36010ffd8301c1456152b0b0d821ec7b2d73858fff90c14eb0a092b0a958301cc60a360105735d616180214f106318cf24581235050fb88e4843cd6096b0515878ac2b360c5b045d87bac3f360b3b318285694810a58850fb18744c2a26708505a6832c43e620ab10ec085824147215b90edc823042c1a4070ac42c318c3dc609e30f465c21618c61d130a8983332810b0c010631854543a2a0b1d0ec0832c4a60a0a390edc85d0c121a1f630e8985d32a60b0b2313b758c16dc0a34a6a182c2e54aa0a33c9160487dc47f0e4df8aa82c30ac2e563615051587cac3eaa1e6b0e9d829ec3ae20b1d0f2687d0c15196e05a60295de4bef233c90b308558418563fdb1484828ac59ae335f056d875ecbe121ed50a8a8dd1a980b0c0138fc8b0246c2a1f711e8a8e48456021e6b04b5855ac3baa0a2b0f15854ac3a2a159b045d876ec3f361f5b0ec085594196214f1063182bb4b3f21f630ba18c8bc79220ccca6fcc3004172a1795058e876043e863ca4acfcc318c15261f1306665c7e618c633c90b3082d842daa08d50615858ac12561d2b0b95828ac3c56152b059587cac3cd6179b05ad8286c2af608eb060382e6c14f61d7111a982ac414721db90ba187d0c3ec60b1d04e28324c3e2632f8afbccb0246c2a3d15158088d22aef30b61124d976c4157a36151e8a8c6ac504d73798aba8317aa6f31e4904d282d242e922e211c9585dac3ed608eb067582bac14561e2b0a9582cac3e561e6b0bcd875ec11f60c6b050d87a6c1976157b0e83824ac3b361f1b0b039c1e416e216a119e48d32cb5720b0704338239c154e16e7053387a9c13ce15a70f3385f34576d7079865882ac45abe0a390adc876e4139217290e94878a42e8628db06738318c163a09190fb18248c9d721fff05738279c3f4e15a70a7e8dd243b2609f90b368553463c60b6905d385774135217ed0eee8292c4b9a1ee8a75cc7ffc3cea0ae70a7e8eb1c6c765ab98ab3855d43ccd4ab98600875c43ee20cb13a5c828ac2b56179b17b785d82e9730c0106158566c3b021f412c9887e6c10b61e2b0f95857ec3e7617a304a682a32de7309a51710962c42ed608eb0515854ac2f361d9b2b1c52ce6180217eb064d876642b3208c10554574e63ae216d11567828ac2b5609fb229cc300415621e2310c6875c42f4609d10e8685d843a4215210466873e46ebe0abaab1cc57443a8617a30edc8788c14716a398582904c294731e6b2b98828ac2f762508a11cc300429e216d104e885824158a156505ad87d6c1456152b06158f9742ad61d810a908a7228073176b047582bac1456152b0f95823ec10f63c3aa3ecc30043f4a09651b008c8543ff6) (ReplayFast.packedGroup 6 0xbeb0bcd827ec11d6172b339655cb6159a634cb396c319cb65a664d0f3356cb6159a16a70b838b88445961e670bd390ac43b9a630d31248759c13f2758d0fd3514b63ece0c67067395234159a528cb896c2954117a1f2d37ea82c942f8a09f920168599c3ece080104788319cc05a1e752cb48339c2d4e17070ab38578413c26189040e929541602084b05b38314c3cda08330599857c43c227754b016c339cad19402dade691f34bf9b1667067385a9c2e0e5d29252a9c2928f9b14f131668318ab79b14f1063187c14110a0c85127c8333cdeaa2704aee6d19343cea74cd052a822f43e5a6fd505928289418ce16670fb38339c2d4e17072cb48559cba524a5505b385b343cda6189040e9112410960c4b06298294cba9962cd8ad6876b4129e09cf206a992345e0974cda8a69133418ce7b4ca266c53c418c609ad0ed687f7c129e161f15db87734159a1d5f0ae88750c81aa0c8d12848c7b43a757b4da1a68339cfa9a528d0ffe85a9cc69b6a390f3350d36159a7d4d95db8799aba9b09b3049987ecc8a9a1e19043e87c628a9b080104788a4342a22091117e4857c2a29b0b470b8b828bc11de1f8f06378aedc159a1dcd24c6599365bd62b0ea326c319c19ce5e8d0eee822f4187a153d0b3382c742f761fbb043d828ac3c56152b0f35827ec14360a5b047587d9c2d4e638d0b838b8842f4e1e6739ca98c34164a09f9258687e9c16ce1e23055885e8c4cd60ab90eb858e36159a152d0f3382d9c5bd621f725865d6362ba21d430eb885e8c16f20bb8acc6c57443a8617b8a4c6c7b3412de77b50eb785e942cca6f38af46d32342cce7a8d0fb395a362f4e16a70b8389f5af51b548d29468253c81aa4a350b0f54a363cce630d0ee685a9c2e0e52a10eb353236159a1f2d2a46d43143ccd648d8f1182ac4651e1f4cac46c599480722e20a446d7ac42be1708d8631830ac12560a2b0a95823ec180e47c8a786c25947c762e20ab86cac04568e7394a386c53c417a217311cf892922961b1ecd16f59b922a61b15d123ec58c368bb23e2f0f29828cc3de60a4b056587ffc941a7a0d057387e4c17de153f06538233c3f5e08bf056b826fcd76a4bb5056f87b342ba247d905ef5e8363ffe17b70fc9879da941b64f504d39083418ce6ff4a106c53c418c61fff04d6876b411de1fdf061f878fc2a7e094f35da894243abe17bb0ea18574414561d3b06465bfd62d4e17a70b3387b9c2e0e0ce70fff82b9cd76a69f50b3282e9413ce1d671284854f42ba21d430bdd9ce5414560beb0bcd989242f7169f5a0fa826942f4a392b12848279a83eb09e7128485eec10f60c7b053d9ce541456152b059587cac3cd6179b05ad874ec13f608eb05cd854ec2e561d672ec882a94d9a164f584f3938d42f4e70f5206a928d4607d70f584788318cfcea0945055287a94134a0ca5383a856143b0a15f104b185db486ea0c83181f883e43b9a0cdea1bac3004d2ea55750f64883e4b2ea1736aabac7ffc15ce4fb53bda965d63b9a4214b4bac300429e209810ac0856443b226a74bf3ac300429e27635253a826042b0215910ec88255c11ae6a75a1aa875c294eb0c6339da966d4e0ea607504418c0fc51961ecd0ee685fec3bbe0cdf0f9587cc42ba20b6b0eb85c1d618c61fff315a581d63ffe09a705739aed4ef6a4fb5a0988c0faef6b0c01067285b941102151d1657825bad76b1dcd25dacb7ac103973b585d287b9c2e0e0ce704d38599c607e43550ee688b2c3ace45b58ea185744957159b58a788318c9d6a08830f938a32c13f658b1051587e14503d4eb5860092ad42d921ec90b43876dc15027cd53bea52ad618c61fff2a5a98ad62b7a1dbd059f8c0fc18061dcd32aa873eaa96b0c010fff994d42aca08450fc295cd43d0215270f8083204607e1ecd0ee68771cec6209c6ab9ac300429e216090bb5823ac15d60a2b0a9587cac13f6087b0b038218c5b4e0cb90f5c85a04efa9653585ad87d6c1456152b0ffd877ec433a47452baa875bc12de16cd16f5925229c6b2b0d230a5d8d62f4a166505a485d242d4e1f6706339c8d2946b1dcd0eaf5c8d618c67c35044187c9cd9a97c35867385c1c29e20c630b04962c4f9aa392b057587e8c10c61f2b0aa18581c3ec61fc304d38599c16396fd59a538269c99a977d58631967542ed61f6b0575828ac3c561f2b0f3582d6c13f6166b0b03855943f46086310ce87d8c13720c230ad8875c2b3ab14f10b0487e14a3a971d58b9885de2a3ab14f106318582415a215b90bcd87e6c14561e2b053587fec12d615fb10ce875c43f4608630ad88790c6b997cd584228790cd9ab58b11465533562cce70d504f3553562eea2cd6b26ac3294748e1d850a888e75449ea0962b86ac2c143f261f673faa503562ba26580bfaac5c1c18ce4f54b7aac788cc4294f55adaa8799aeeab1e310ec455d562f761ffb16d351d56103e16cd060f56d56117a1f2d067398d5411ae5954b1aac5a9cf4a943558f3582dac14561f2b0bdd87fec2ff62da6b2aac54ac2ebe1dfb23a256556180214f106318220c3e9e28cb04fd85fec14561f2b061585dac16d633c9171091652f4ab4a55262a949542f4d4a55be9485994e7495255afca89f5ce74a72d905b385b34ba514c5596c48232c18a6084b2c2a89f5c2f4d5855acb48559c16ce56b12e945415614f67395202ac7cac2e5633c8afcac26942f4a166517108e4acb1620aeb35ca8b24c5b4d6b958f1e85cf4163973958600853c42f76087b053d828ac2a561f2b0f35823ac2e5645958bb887dc415a21ed113d8526563ffe16390efc85a142b9256150eee8b31c3bd21e5305598b9343b660873052582b2c14a60c250fb999454157e15270eab85edc2b5e16ef061f82cfc2d7e0b05268a8547c3e5a1e3d0b9e82c742f76087b053d828ac2a561f2b0f35823ac2e562e2119e48b0243ee271c50faf87e443b9e1f3905a28210c12c54d158fff9f054e6f25914b28adc454f82a2deb2c8ac5fb43c261fbd04b15c456822a1e77045e824da822b1e67045e82fbc2a7e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc410f1a5cc0eda061665043285c1c2d4e73a4ae81c87542acd6d0385829f80a9a073cd718945d40e11e2084b0b258314c3aa61ed304198a75413e65c030f448244412617e038b8385a9cfa516e03ad568769a9c07168b0f458314c14a60c4b1dbb5e80e42d230013d645a80eb07a41bd056692ff4154e16a705829d00ab80708f1163a95d14e0c97403863387b9c3ece7002a201c30043ee2177104e8832c43b0170038b8385b9c3cce1ecd2bfe9e4f410ce08e705839a8e2affb09a50bd28e4ac4a1240b13e588257a97fb0cd90b3287a94174a086505ec85f642bb266fd06488221c122e1f970bab87c5c132e0be70ff387b34cefa1d97251c916d4182e16850efc87f746bdd66fd8b7391df42ece1e670f6687d9c10ce16a730be82c1c4492677d047393df414ce73dd054382cdc3e6e60c5251c827ec8b6a0a2b0eeb8566c18b61df9061c966f29efb1fd706179aab4141d677d86339e4f28efb1ddd061e854f42d4e1e670f6687d9c2ece617d3cbe915f4cafa597d3c9e8791cf4f9657d8b239e9f28afb09873d3e5e5f63ec27a7cacbec239cf4fa0a870ea396ab43b0d617d86318758c164e08770ed7827bc2e7e17f704479e4f4b5597a7d8478894242f761fbb063d828ac3c560b2b0ad5879ac17d6179b04fd8296c173667bd04f88291c184e1ec70f438571c2b0e0b873c9e958e48a721f872dc88ed34108d67bd86339e4f410ce43bd0e7b879bc166e0b5f35568243a877b3a7131249663418722249316889bbcb37a0a6735569f402b37b1f370aeb8775c13ae6e311da682f5a837b6d3d2c5e85a8444921ee7063394af4104e0c570eaf87bdc197a1d050b968a5b2a57b318d3ad68569c997a7eb104e3950a2997b7d3d0acb5d2f63bca17810b2a87c74166978bd85658ec3ab17b1e672b9e83244110e09170fcb85d5c132e0be7065e874142fb26870ab9ec5b9c160e1f6716f582c14ea920c670ad3832f43dce16a72e9e5f4f62e5a4decae9ec5c1ca8516d3d84738219c3d4e5ab9229e594f6c312696ca29edc4f43ccd793d8b5087b9c3ace17072a1e5c4f6b47a0a670b7382a9c160e696d04298594c18a61e53042582b2c406e3b0ead1ec2a9ce47a1d271b475c8f6160e0a6736ee588f610a6165306298794c10960acb101b98d02a87b172d1a268e9c44a11783d85828b022b07b1ee73aee832f410ce16e7055382c1c11ce57dcafeec2f0414ea0a4d0eae8fcaaafbb15a73dee877343ccd7bdda5ee8287cdfda635ca5eed4f743ccd73ddad569f402a7bb0a670f539b774d2da2deb30c45b7762ace4ddd8aba8fcdaebbb76dd0bec8799c3b9a0867055385b9c160e176704738b7acfdb941dd8efc8b8bafdbb61890f538299ccada5548bb6ede874159a1f67356e51b76192a5f5d0f2a56b762aea1f9eb56ed43743ccd4add8400925b43b82616d0bd050b76b9ba1f7d27d657376100208f1052c8596410421511226ed2234160178dd8b0d8246c1456152b0bdd8fb22a1bb2deb063385a9c2e0e6f5cafaec2794f7396f5dacae82c1c11ce635d053382a9c3d4e16e70ad394d748c3a696ca9aec219c451d635d8bcb832dc16de20370b7b8212c14960c530f298214c3fe67fecacaec33a43a0a1db133a485d9cf4ba0b030b818577c14be1e6d1cfb8562c18a6084b0ef65e976da3a08e704339c97294bb1f810ba85c976160e645ca92ec27943c6a1e0b04858314c14a608cb06258b6245875645db0c49b274143a15672b0e9d2741002789d04f285874f73a2b492bf687e04160216950b2a9a7b4df917b9d840087ffc6e2e1e6d064a8212c1896165506298294c1616158b0f258252c11961e8b0ae58b6248ada0b0105e087704149a0a7505098557411fa09630ee185e0c3e3a15451da48a9bab53b08010f198212c103a1ded0ac982494ddda79ed1d375b27617e636ed16285d276a2520b67064a82f943ca9789d840082d9c14ce1567064a879b4a252271704258312c14960c5305298794c18160b0b0f4585d4c3faa0c750ee082e842fca1f813e8ed65b42ca95d1d8ee082c02da3b0801047885a44132216f1052b8765ce23a1696b48ec74e45f5a1678b88ec32543cda1f8d0ac58762c18a60a5304258332c65d9561d86459fa241515461d843398622f43b08f127f6832b4155a0bc70fe385e5c10ae0cb7065782dbc143e1dcd37f6877b410960a4b06298794c10a61ff33ff685bdc3a0a53ecbff6c7f74d2da2cf6b7f6c55d42f3d4fedad5c85b9cd7d957ed84f289a3c3fea2d89194885a2ad7db0aa7058298fb4e6d953edb99898bb2c7db65ed0b5387d9c2e0e0c673998537b629e208090604973b2cbdb1f67063394bb2f3db5eb10fe082c02d3db2d89046582b2c18a61e530b4582a2c56927c28b776cb624119616cb06298554c17e61e0b04258582c2caa1f1d335854bb6b9da48ecb176db2a4616240ed050c573b6428a6ca90f3582dac61620a19051587cac2f7617fb2c50523b6d95230b1050c85c1c81db0c013e549628413f617fb051587cac1856176b05b58b8843ee245ad0bb85cdb688da16a13e3682c1c14ce08670f338239cc3121ea732b6da5b42b4d456d840087e04b2db089d05065a5b662be0800a4b6c20049cda0b0130b6c7e04182a1781050685a7416694e6d840082f042b2a17c10526829d43aba3f2b05098770c2a8a09f9326a8a752f8db1dcd0b66878bc112e1f470b0f98ec4183d446da036877343c5e08970b0f8787c2c5e17472b96501b6160e086737c48799adf5b1fdd372453eb6dd620962bbd6c79ac13f61f71043187e4415060815050652eb61856235119ae97a9414561fc31804576b63ffe6dad8ad3936b62fb20ae6bad6c74142b4d55adafca85dc2cb5b2c09370c516b63e4236b0bcd6c2864183269ad84949a922935b0c630f6a82b6c3db609db0515854ac16561ffb0e7d82fec7ecd66ad8f9688b9a8d5b17a7246487e9ab55b0ce93556d26545e1a09a704f387b9c694e1f932ee69c4b42cce452d0a9e87d9c19ce25090bdd821ec14f60a2b0a9587cac3cd6) (ReplayFast.packedGroup 6 0x6433978e93d8c56023c84ac19d5d8c194d6833990a8d80418020c071215854ac16823e08afe9d3724d2da6ddca7e9d65a4c5a61566abe9df894ff4a50652da95ef4e130a0962ade9c598452125352a5e9c5f0c3f9209cd059c98d243b457dd3846582b2c18a61e5305a9832cc2ee6165324e99674e2d6617dd10535274e3f921ee905d4831e46f3a17a0bf69c5acc11e61fc921a2831e43dd156d385a585f743d4546d384298314c2a9617dd2569c760c3d4572d38b168e482a5a71fbd0b7158b4e12ea42d38ec18ed7af9a71e833ca95734e3ffe7b530a8f5334e78d640d2ba69c23c4769239aeb269c20542fe944d38ec187b0c12c6098531a25234efea645630fff9594c124d40d3b7a98799afea70c870af39158adea70b0705539158aeea7444513af55d4e48d615a2b3a9c58b46a0a7b62bda9d5d8c2e3d5b53b9a98cf2466be1da6b9a9d954c16cd535385969c492c6a7246b1daf820742b46084b194891112eaa7081d2aa9db94c1495655384968899c6c2d7953af298258c2d86096d05f69454e14961e5320a9c2d2c2fba15a2af29c2b2cdca71e530ac189d7aeca7097505635594eaec608a6b329c79b43fda17dd04258292c18a61e53046582d2c4ebe44450ad15714e18022cd71e6b91f0c411217d505ea83064122a32e6b429c7c8cdd2665932bc993e4c134e27e70b8385a9c71bd4f93bf4983002ef27653d37d655e4e134e576304a4855243a4a17253c898799c154e0b070433823c43d4e176705339d64efa2615f0aac9da5b47e6d659384d399a4c932655130b539f84a932716f537f19a44c2d4e17073f105fa4e19ca0ae524d65ba4e3cea51133a4991a4ccd2709a72fe651a4e134e086705b382c1c154e17670ab395d8c6f221e6d0452820cc670215ecba49c269caec608a50e9285c94f22622cb0f3382c1c14ce0aa704789ac4c10ce37910556832dc2bda084b15bb8314c10a6696cb589c20cc14660c530f298594c3d4e6212be89c20cc14660c530f298594cc4255513a3aa87b343b9a095ebc89c5a9c2e0e7112b489c75bc3d9a0c6eb889c599cd7455113b7f185a9c134e7e13abb1879243a4a172525095d84e54ee09e50af687fd4fa8a08430671959629427152d0b839484e2cce7c12b109da5b45bd62776be09d038c10ce1ea7058382a9c2ece0a670f338759c6f221dcd05198794c2ca65fe30ad3832f49b855fe3b4b68bfbadfc70a2d04d395d8c3c9209490aa4874942e4a16a70b8390f8c2cce4a310ad350f8e19d24ae3052a8299c160e0aa72971820cc14660c530f29832cc2ca64ee3251c87a9cd9c67ce30bd39638c3b4d4ee38600833942dca0a3736719f38c3f1e59630f0752b8e2cce40e30f3354b8e11e217670433857c2f9c7165334b68f8bad9c7696d1c655338e16b61f5b0515854ac2ed6156b3db15638e2f0a45b4b471c7764e1c548e384ec93282e1c73cc9060c5438e1856176b38e25038e94aa6b95053d901549ec717bb1c828b042aec71f930b339e98a8ec709e5047a5ed8e657a14f0adb1c274c39e63f70a5b1cb3dcff922d89046585b2c3e3a0c530aa98782c1096160b04f299ac28ac7618934b699082b2c71d430bc285744151a1d3b059d87cec14561e2b0f958566c2eb615fb042d976428cc7653d26ee5e98e19ce6a03052a822f43ece6262a931cb15c2f6162638f7396c0c154e7862ae31c25d42d2d6c638b4b95ac418960a530f45820543fe97863858385d9c10ce1ea73fd15c18e11e215f104188a9ba80c7177525d15fe8e9f8608e729d182c148f460c670b8396e8a8f4717e705b09dc0ab7471f2d35d1d370c2b4d4ba38f9696234c74553a386749668ac7477da319e491a0afb470c2b0b9588d4414561f2b3846823ec13f60a7b1f145668e18ce0b6724e185b342e0e50230b53979943cea17752cb48559c2dce0a672b58879b49c060b050f96988f4af12084b06258292c88920c5305298794c136616730465824cc2b960b4b16c49688c51b64bad19e49c48c2f4e632304d285e945c42392b2c5885dac15d60a2b0f95823ec2c0e25c4b191ddeb4145617bb0ffd9648c2a561cfb12e285fec3e560b6b34915648e2ad669238fb887e44c05171238600853c4bf2a43550fb89deb4ab5a0ad10f68828ac3b02176b059885822b44758d937019bf0c2f8a0a250efc827e4975a1619216e85e9c3f4e33c905d397e542f0a0cc53bd6962c414565754a811c336417b27d010b738299cb5596fc38e8c96ab29f8716a12ee1879d4b78567c3862087fd28f87161b18f698122b7870c67058287cb445ce16a70b838942c2cca7a82aee1c299c2dce75c2a6e1c5f64a7d975c3a6c1876c418ce156705b38239c838649c38f9685a9c2e0e60a50eb35070e2d9a618904009380c3cda371704258312c1496164b06298294c3ca61d530599859cc1616158b0f258252c11961fcb048585d4c13e62d89306192b742db26d83394182c02c18759b104005030e100208f135c1820747d96084b06259050c3ca60c53052982e2c106609b3049987ecc2b961e19256c98a0c2be20b010ab6820c43b821fc1153787e342f8a38470bd8827d472bd41438400823c410960c4b06298294c10660c0b04998242c106a4ad93ec1857c41602156d041887704a7055c438400823c47d96081d0f298212c1896098b06298294c106609b30b398242c2c326d83058087704178217c13dc185ec414a24b82bdc1c54942f8a0c58b5c1c2c94ab054b838af8855b4a70708f10af885d1454dd7d83840085e0496056d83b0b6820029b075969063397a0aab07080104c98564c124a2d8904658314c10961ded1d378edbc14a25188af41d2a0c2cca08650b8385a9c12ce46838f969ea0e64ce3b17172d97c0a95070b0533565ca0e10021dc1204158a0e100208f10bc087e04108245c90af8820c42f621525051282c62b10708010ee087444160208310fc085ec2810708010fe097f72be07226718658c884100577038bf385f648e0567039a15820d28e0717e70f96937b2b6071e2d06339cc0a9607)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e7058382a9c3b4e1d9305fc85a142b92419b24998b854140a1fa704d4980aa8337154904128de4410660c330519858cc18a60a530f298754c196609cb041587b2cf31217dd04b19f5143dd2301f0fbe8244c13520ca334105e26e7d464aeb0b7c85a943b4a0a052cf59952c660a681b0e8a827443baa089505ca82c74a8360a2b04358306c1636169b0fb4824647bc60b5937a285df42c2208e3270d855242ace16e7043385d9c11ce0b0705538de44fa8a0c332490829d29c37176705838219c3b4e15a704f387a9c2dce0a670bd387e9c11ce0aa70ec985a142fba5d33319993f4aa83708ab0f3585bac3a7609bb1e715a06e18021d810615858ac12560a2b0f15854ac17d6167b06358286c3d360cbb0b8d8301c3e5209192ef5877542a2a0b1d0e7e8c78abbd70c6305ca85d54163a2ae30f7e82bf45efa095cacf5c30042e021795065887754e1d617bb0fdd9422414561e2b0e7e82bf43cd60cbb0f7d85c8c4b3a3612a575c300458125f7933a98bd8c3cd617010bca832c414561dd5387585454154a0b1d0e7e8c7aa91d70a65190a5c3ae29e250a51f51877542a2a0b1d0e7e855a4c6d616a51e899322460760b110515858243cd616d11b0958daecea628630ab5828ac2a56219312f5821b42da24088a2b5c7464ccd5796b84b2831945c422c091e8a97de42ed6310517b1828ac2f2a0cb10eea85454b549666b84788942cdb5671cb313985be4160a0a0523d5825242a9208a504f38259c2dce17a70ad387e9c10ce1767047382c1c154e15f10419858cc18a61d530aa58272c3d9617dd226992b4a8f57176705838279c12ce16e70bd38219c11ce0aa70ec99ac2abb571d933b395b6ae18020c630ae085c042f2a0cb123f9937cc95561da50fd282a94148a6e4b1e8a8e484cea61f630eea879ac11da1515051582c742a0e3748a555d4cac2df20b05050285d9c10ce6b2b04a482294104a09e704b385b9c2f4e15a70fd382e9c11ce0b070553826a46f2208330619858cc18a60a530ea98272cb6c61ecb22695acae160e08e70b73998aaa6573d1526718e484cea632153219855949e4a1dd50f35825ac2a2a0a2b0f1582c741636155b045d825ec2fd60c9b0a8c8ac7cbf161edd0666598ae2df20b0505028e85414ce0ba7055387a9c2b4e16d93b399d0ac2d127fcb0bd35d0ae100215670bd387e9c2a8a09a92a32900ac160217c93015c5f743dd1402bb2e589eb2ff9738430eea85454163a45cb051585aac10d608bb044882a843d521edd0666859b43d4e15a70b6c8559c3f4e15453a8185fb2cb97098517565172e29e21e6b1b0985b444d5e2d2cb8e5d1a2cbd967ecb0a829c6c2fd97454b216557b2e18c61da5055282914dc96392133a987d8c3e621e6b0476828ac10d615eb29a450b2e29e20c6332a59b52c3be21f3125a58745413a24e8b1b09828ac2ad61d6b0435857ac2ef61ffb0a9582cac3e2236010e7d8276c59c21dd50fb182e5455994b4b8600876041856092b0515854ac69362d2cb6a5c30049e66494b23c587602ca97783d2b455152e140a0ab1341993c94c865494b86158d85414560b050502879accc963612b725c53c43b4a0c451a8285822cc970c010a7895a2c8f161d8116af830ac2c56092b19af828ac3c56152b05f58226c15b61d3b050d855ec2e360c0705b4854644a9a08892fc5854545f415f8b863182c7415520b950acc855f4dd15478b8a788318c3a2a4e8b051585dac18360b1b04bd87fec2c120b690a8c8d80417c233fd059482c74172a20250eea88c042db61e2b064d92ce46a2a6e8b8f7e8cc0a9d170adb107e94692ad1717bb17769382a8d170c010a78822f43a7a2b010bdd821ec14f64f630515854ac3e561da50f358226c15b61d3b057d823ac2e36172b0a8c876043a2a09d11b0987cc42c120be10ecc8d45417fa08c304ea8793415196b0b860085e64694e7ff330b987cc43d8a7273067387b9cc4e60a650ed282c14bc162b010bdd829ec14561f2b0f3585cac47e23612af05cfa8c98164e0b860085eec18f60a7b051582cac3e5608ab0f3585bac3a7609bb057d854ec2e5628130ec05302e494a0c010a8a87454163a1d810e7e858acbd4a1e2b0491823b43a0e1692bff9c30042e02179506589f3cc19ce1ee723f9d57cc9be673f3178e82c147d4573f385ea877542a2a4cf3058e87b1416223d12a6f9d3d8c3b4a2382aaf9c53c418c61d3d158085eec3f76087b27b1828ac3c56152b0ed282eac3cd60beb044d877ac11d60c071b0982aa42da20c110b0482e6416222ce115fe5f3ce2a0a0c69055e892aa99e714f1063198dcc14560bab0f3582fac1136361333a982aa42da21da50b048304447061f6b057582e64163a1e2b0f9587bf42afa15690abd8581c660563738a7885dac2d3608bb0edd85eec12f61ffb0b0482c746c020c450e7e855a4f96659f91761585ce3ffe4f330ab387b9c15ce56733b39d5d8c13cd567385fc8339cc4e60a05239987b9c19ce7c72b939c5414157a3ebcb139cb02456022d7cbe39c300429e21fff2bd9828ac1856176b0bdd87fec2a0e1d810b048745417c20c4505738ac046c0233fd16be85a947df957b38455879ac2dd60adb0e9d826ec15f667530ed285414160a1fa726d98760c13cd4db38ad38279c11e214f10fff82b9cd566152b0475858243c1215f105b685fb410960c4b05258314c14a61e5304658572c89a656d2b559c30041256093b043d8760456022812be59c53c418c6176b0b4d822ec3b7617bb04bd87fec2c120b1d1b0087d8c188a15690abe8bb0c180616a515a053cce2da209d116af55cce2b9644d2b399d9294160147338419858cc18a61d5304258272c3d965b44b199c328c3d867dd304b1574ced2660c5304658258c168a0ca50f798794cb2671d832b695a4ce2a964ad2a499c2acccc660a530ae59e62282670ca30f619fb4cfba61e5304b18772cf3116633865985acc18a61e5304658292c6685723395809fe14725617a527b15f0ce2d4233c93f128cd7a98674f6332198ac04a0c9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdd1db05059ea34e2f5f3d539969c980e5dad0f339ce9caf12618912358fb2c103a1e53062585d4c14a660c30ae593c243ffe16c322228258c3b46395f26d387c743bba24b30b1293e9c3bee1cf704bb95364a6a54fa78fff96e9c3ebe170f05a782cb48e4d5ba7aa6c8759ca6a61da6b9d3c78946f22083306298552c13964f0926d3c5b0c888a634504b15969e864e379131935e69e165a3d152ed88a09cb3922926a8d3c942cbd4d61a799af82864af0a78dcaf53dea9cf94e246b335387a0cd85166a784d185b0cc54d7aa7846587b2c18a61d530425858cc40a162a784b19e29cf94f15490f128de4410660c5304258552c13966b26bc53c200448d63ecb040e8a4ec3ca60c4b0f8e832742da6098b052982834121615cb272c51c9e185215d1250c82862d64f732736e4857b2e64f09a30b6193eb2c64f17dd31a950c9e146616330f298754c4ebe41530f6591112ca4f098d390387b9cdc4d59278eba9eb1ad24f0ab10bb85249e1066163306298754c2a961ecb05ee8b07adc4f52c70eba9eb1c2d4247c70f24825242a9217251bc8820cc146616333e898314c3ca61d5306698552c15161ecb15a482f743b4615a3180f8907cbb5a67c73e9d8d29c2b4e1d670b16976c451ba6c3ab3e3d2974100147c78fff9158cf076246b05ee9b6b43ffe0ae70ad38759c2c5a5db1148f9b8645bde17a6b2e3c300429e235ab1946825c415a21ed133638586c14560c2b0bb5876042c12166905628d0eacd8f30b134d682862f58f6ac71bc88e2aad58f0833062982fcc6a5552c7a423833642cca1ea505d297d1c2d421fff0f3382d842b4e0ae73e808b17c3ca60a33052582b2c6f22250b197657d1ed08e15a7128592d1aee8f1fff3e238bc74fd761e6705738baac3acd4b47860087ffca67642471bc8828cc2c661e530ea989d7c82a61ecb22648907cf88e2f1d3f5d8799c15ce1d670bd387e9c5602361533a985744860a0ab10f358775414561d150a8a8316c3b025305058e5091eb88e7c47849695f22b88f1fff3f5d8799c15ce15a70eb38ac042bb25d031fbb5a11e3ffe4daca423c799c125a518705b08a3745e3a7ebb302287ffc15ce156712859661cc312246b040e958749c06084b06258ad2418a60a5304198562c126679870eb39ba64bef17987be148a4eab30f1e4926199baeca20e1d66a8c3c7ffce90e33c90615824ac1456152b0f3582d6c11d60c0717108569c15ce36010ab38942ca6761d672b7d85e9cc5a644c91bc85d21e5e3a7ebb0a788318c3ffe0ae70ad38ac044a16533b0eb39216c642a796b0ae89cb4ccea6350539c2879ac12d6156b0bc2821143f0a0a2b0f15854ac95d61f630b048566c18b61f9b059d856ec16f61cfb18e3828e4b476623aa883c55246f22083305198314c3ca6168b04258552c1516703b15a49f0a43b456a07841a9281efb060b00b903c2b342f9a0bcd32dd85a84d4f644072603c799ce80f0b610ad35501e163e0b610bfb5101e19d252fb1a5387b9c6ed21e670b308cf2452120c2b0b15824ac3a56172b0515878ac2a560b2b0f95879ac16b608fb052d823ac180e0b9b053d8b8846c0256fb0bd3907ec3a3274a52be987e9c6f220a330f298594cb3a541fb8ed38b17c3ca60a330f798de44f5f556fb8ae888d4c154a7384bd7dc5e9cff4a41dd10c082514bb7552fb8f6c85b6418c61fff1bb48799c15ce1ee705d38769c2ac2166119e48a424b7a60c2b0b15824ac2e560cd5046a828ac3c56152b0f9582fac11361e5b05ad874ec3af608fb0f03831ac3d360cbb04758301c14f62e211b009e9eca2f60aa5052287d8c15fa29530601545ee29e20c630ab2827143d8a1f632f52858242afa2b9b100b891a2f4f715d10bc293012d4f70cd90f528d29c2fb20bd90aec8799c3dce33c90615858ac3a560a2b0f1582cac3cd60a5b05cd8569c6ed20ba70ed38b17c3ca60a330f798292c6f22250b0ab3976ec2ba25d41055885fb43f4e0b6d0eb68ab6458e95dbb861c96b24f6220ab10591823e2cb771fff146e8bc74c5767ebb05739c6ee9d7617d90bfb992ec3eed7ebb843d890249ec56ebba95d8f50a9d7737690ad38799c3dce2c09055e8f50ca5765f78a55dcf50caef252bb84e89ec62c5770ce90f73912ec2cca4f630fff82b9c3cce64bb95808a7e28977673b27b1980ec3ace1fff1b0a82b9c6c021e6715809216c2ba273850bc292bac6bc9673b84d287ffc15ce1d67399d8799a967715d129bc5cceee466796aa99ddeb6c6f22433bb729828cafa771d7504f289a3c3fea1d250b4587a2c18a60a530fc58252c119617f306258752c17ba43c90af68568c2caa16130fb682a542f85463ba669970ec3e3d5a3b857687d0c17721db90f2e8c02ac4770b1d06318dd343ec55c3b8aba9198ad877291f2c1d8286418321d8f05589c76af0771d75341d560eea7b63d96b41dc91ac90770bdd149d5c0ee3d067d450af6580ee3ff639051f885ff6e3a4a37910419858cc18a61d5304258552c3d960bdd0ad18857c3b4573dbb02294522a7b70c2b168e828ac19621f310f35892443ee175db8aa5904a4169565db8f6c85f34107a3a4f34b68807c10a571db968e8bc5aa3b715050502855da83b709a90aa28b9343dd16edbb96d974cc16da0a63206d85fb28db7246b16f75eb6e179a7552ad6dc76043f220cb11b095cb6e100208f1249991b4c8e6664db281287ba42be217c133995936e3c6609330e998314c14a61d5304658312c2f965b44a06dc212c18960a4b06298294c3ca608cb0ae58258c89a609832b695ad6e10960c4b06298294c11965733116d5f56e3cce086706009716c59ae588d058387a9c14ce17a705538769c13ce1d7d041e85f3412061cfb0a95855accea61da51a498b7bc3b02154b0ba58570418a6155304298202cd2da7d48ae2dc559c160e1ea70b738299c11ce0aa704f385f34c47a5592a42dc295419ce2bc33cb5915ac91d650a5146d8942ccf35779b8497825d43a5d679b843385d9cf13609e70ab38259c3d4e16e70bd38569c174e) (ReplayFast.packedGroup 6 0x46dd25b1944dcdb061de10580824243d2a7d1cac67d7d7411ea1f8d05e09d2f4160160cf84ba8297a819f5763049f5fd3eaec61ebeafa7c764cd71d6f4fa0279f4042e0e22f73e7192b8a8e9f1fc10ee0831d2b69f16a70fff99e3cd29e0c370f5b876dc2f6e0a77045b879dcf41a1ed7065e85f64160a152d34295a53e3ffe0ae70fb39393cece5614fbcb592aea829f1dcd3fd882b7cdc9f5db1148f5393e2a9237912ed6820cc14660c530f298334c3c16168b042582a2c56920c6706738279c160a1f933c2785fdc809e0af6bc27c32f43dce6853056695e3c809e3c6b3fc75013edfc67e12bfc7c2004183e0b9f0b969d84c12bd578f8f1682d9acf1f1d4923c7c269cece634a6adc7c30a4c34d6b8f8f919423c134e16a726c7820143ff25d8f8b838339cfa1d4d8f8ed89063c6f2216670b838319c3ece0ce73f5b9f43c3c0a44c90bd35063e2cce1707063387d9c19ce7eb73e87878142f4e250b216956a3e18020c2b04bd8760412d215dcb147c2b6c2bb60a2b0f95830ac2f761d1b39ed5523e99a6588f0afb5123e2df27eb6bc47c29ec5601588f8a829fadad11f52771d168a47c6519508f856685f343f9a0bcd12858339c9c1e1d251bc8820cc1466163306298794c3aa609cb0f6585c1c8a1e7d0f84d38599c2d4e0c670fb38569c2a0a4136a287c269c2cce0b670b538319c3ece72070f02828142f4e1fa72269964ca9c1f09a70b338d29c8dee16a11e2d82d8418ce17070b5387d9cfd6e08650f738ad1c16ce16a719e4830ac2c56092b0b95828ac3c56152b0f95823ec19761efb0603829eca7ee7eb70b7c87814140a0ba73a0385b642f4e5ac93cd29f0caa7ef7407063187fe418ce7eb71b00886042ce21e050502823542f4e1fa73cd287f147e960c030bbe82bf439fa1f630b918238c199a166d35ad85fb28def74f7043285c1cc5ee08970f178587cfd6d62f78fb3933dc11ae21451686992ea99ef0c67209b5d3de3ece7a770a829fddc91ee0897287b8b07291ef60f70f33943de157a4f76b07bc5cbc138e4136bfbbc7cbc458a0b97209b53dde180214f12cbb876442f2208d710a2879ac12d61d6b0515878ac165608bb0bdd8c0742a3609db1982854542eaa35f9060c565de2e0e0c673f5b525defcee096514938cc9c63da21c8bf3bcd634660a0adb04ed828ac16560c2b0eb59100af4ef16a70b8387b9c3cce0c673e3b549de140a6926b13bc78142ba21f70be3bdfadc2df20c650ed287814140a5db705d382d9c80ee28db0ad38769c2f4e63b70fd3501de3a3215a7060085b646ed2485b38e58ac042b821701065885eec145645cb0b449d0aac76f16850ae485f7483b55db785b38dda490b61ddd0bd387e9c2b4e69b724db8559ad36f1d193585526de3b4e28db0b428572482666edabf5bc76c419ce4136b75bdf34cf2a6275f0f298292c3b9617bd3a6956ade3ff265a6b55bc75d4b24e7aa7319b9f2dcc31258b6be5bc78943a4a379104198314c2a9609cb26d382f742b4558b79f658207448d657670f298212c18960bdd051282a2c17160c530529823d41816090b0ae591d5c106a4da73e1b85a8ac66f080104f29b274e26e081d30c48212c18960bdd06298294c2caa0c0b048595d5ae26f1d253e53544dea4ba67032d4e504ded1ce1d250be2828943ff20bf90afc9f55c14aa1d750be69649cc31216a12ed682f74d06e34a6be1bc2004886e0bc1058085e041882169d049a510de10020c4d0fe09281ad06f15a732eb9575c3dce57d704b285e9416ce17a70eb3858b4967557d78fd385e9c3ace7bd78ae894f5c523e78570b169a45aa7af14f1063185eec10f65b670515854ac2e863faaaaebda35c100165d784c69ea9c7d96081d18e58794c18960a8b05c58294c2b9644d70b2f82bb4149e1fa73c2b8a47c2f76087b053d828ac2a561f2b0f3585aec11d6172b17109ce54115a15d13dab825c289af0c9523ab91d8c2ca968d784f28b0ecd93a1655042587f0418a60b01064587e04569257ecababc32543f826a06a3abd369c73ed7b5784008300411621d8105c082c043f8243578af285952faaf5de72f0b82634980e34a72ed68569c3dce14f1063182bb4b32e084f0b679e15c523e17bb043d829ec1456152b0f95879ac16b616bb04758301c2e562e2138e28d804115a15d104b896d9c2e6217430b0487d8c3f0a2d2abc2bc300429e20aed1ad599b1c651a161b0f0d8246c2a360a2b0f15854ac16560c2b0bb58566c3ff61f9b0fad87aecaf0a2e2138e2822b42ba209710b98822c42c121d810fc2878a4f0895997855e9ea5c2f4d499785968b0247a2a328d10c6825945c426b090fb5879a42cd21e2b066d8fd32f52f4a970eb39aa5e165a65aca54bc7e9c29e235ab33638ca342c36091b0515854ac1856176b0fad95e145c42250b30c48207410960c4b06298294c106609330ab39ac5c12e21731238685824174e1f851bb55ac5e10020c010478853c415a21ed10b04876042d1215c1226e5d45e18020c19050c9e6b42cd21e2914005a45ee72a79ad0b0d8546c14560b2b0eb59438abc2f1fff26039705c157e09df0a8f877dc169e1dcf0558824b451ba7ebb168e98114d08e5148ae0bdc05c3bbe0b1f0bfb85f3c15620abd049685f6451ba2d1d10cf5c05ebb5a15a73ff38799a802f158332695ff9e157a0b6737f3c24b451ba7ebb128d83064d8762e210475854ac12563c57178b8763ac7cf1fff0a8f82d843bed5de7856682734179a1fff2c739bb9c157e1ddf058f85fdc2f9e1f4f066f8a3742fb20abd1b0a8d222ddcf3c5b2ed69739cd5ce0af7146e9faec5e3a71bab573c2af4f95242e712e18a374e37542e78b279b8645b895ce78fff8277c3ebe1df705a78a374fd76361539ed5639ee80e3c5ab473d949c525249670eba82d9cf54e57671bc89bd9e10660c530aa599d9aaecf246b33b3c2f742b4644450ed156d9e180214f10bdd821ec14f60a2b0a9587cac3cd6179b047585cac12e217310458858243b021e2916355259e3dce416705b35459e3c06)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed10568876042c12166905629c7542fd208b91c9555ffe3afa76730f3385b9ce3fe1ddd148f85eec10f60a7b0515854ac3e56161b044d85c6c2e5634cb2f7f85e9c17f215673aed8b7bae3ff47490bd382fe42ace75db188f57bfe18527f890bc285fa42a3209591c9551bfe159a7aff9e2d95d8c829e5cd2a57fc7a4c3f2636010ffd8301c1456152b0b0d824ac10f634cb148f8f65cd1c648e3060c828645e2e256d3fbf82b34ff617f7f8f3382e9c3b4e17a704f387e9c17f216853be45edfe125a737f26195adfe86fe5f7939bfccf24568e5065166b50dfe14ca1da51f1d955fc9a062cd719e4555fe56022b470bdd829ec14561f2b0f3585bac15b6172b3c62505fe157a0b6112e1976c492ee28dd375d559fe8cfe080523c7519fe957e09a70fff991fcdf7e170505238245c3fae0c2f0657856bc175e7fbf2bb187ebac8ff1fff0fb08221c150e16470ea387f1c2a4e17272c199fefe3e4609cd28475befe694e76730f9187fe417f215f904e685f34179a63df38df9f6fc195a1f6f375f5f6fe8b7e6ebf0be387e5c156e08af0b1f97d3a8b7f15470e8b828dc105e15ef2fa75c6fe19221f070ef38545c10ae1f572fa75bafebbce0a270b2b856dc2d5e17df291f5eafeae1a2b013fc297f3a957f0801047887ffcd17e15010e8085bc43de215e70aab82d5cf17e5763066b5e2fe3e465c632dcf5a2fe11e21fff389f832b4155a16ad05e387f1c10ae0cb70b5b832bc16de1f6f0bef820fc147e40cf05f687c8c3ff20bf9062585bdc3c9e0a530bec87a2cb27e0a1f0eba9c0bab27f0b613dcf9005c2abd713fb21f825d4987e1f230b63874dc165e1f9f331f5d8fe3b021e291773598feef361537311f87474144e09570e77948fe3e7e448eb11fc7a5cc19e166f05379d94c826d4c3f9a538269caec61e5eb21fd8b7c8f1e1f230ffc82fe43d4e1fff04339877cc7be5b9f0a8185c9c3eae0c7705d7857bc2c7e1f3f065f82fdc3a3e08df38ef85d3ac7bf1fff0eb28751c162e1637061785dbc39de0aef04f7821bc16ee178f0f379c77e2fb20b613dcf5877e100208f1040e8312c14a60ad3048587a2c183a5b9f05b287d9411ca1e010f1a8e4ec3fe962df852a9737c3ff248deae6fc7ffc89be716f0b1b82bbcaec61deea26fc7ffc3e920bb72bb1859da91bf1fff0f9182fe42bf238ab0b509597cbabe716f0fa482a1c3bce1fd7051b82adc2b6e0bb7043b85b5c166e1dd720af82f5ababf1fff0eb28751c162e1637061785dbc39de0aef04f7879bc16ee0acf0bc79057e2fb25c2f3deb858b4a61a17a5259d5597e10022c3b04f28292c3ca61ff30f539c5bc2eca08e50b2a82a8c77ed5c5f85c18268c167216c33de95517e3b4615a30f4198f22f0bf0aed3c2b8a47c2f76087b053d828ac2a561f2b0f3585aec11d6172b04568b884e389479fae179ee7e157a6a96adcfdc5bc134e1fff32cf8249c2a4e15570eab856bc2dde0c3f20779623c3bed659f8b839d3bc19d217d93a0f85a9cdd3d719f8f35875ac14560b2b0bdd8546ccd8d6e9f86319ea7c3a3a0b630bb18289cb11d7a9f86009547c19ca0ae50aa3828bc11de0c6f123598624f0e26b8f040e9ea9cf17a0abd04258312c3ca60c53052982e2c11a60833060587d4c121615cb338f9147cfa1d671f84b796c7cd83e7d0ead8fc2fe43f1e0b6105968775415b609db051582cac2ed61d6b1710989daaa3f1f6706339307a8a3f080513ab9387c3cda6c290f419cc9c72be0bc505c29710cb1067062a70fc200411e2083520619f60c16021fc105e085ec414a215f10ef0855b43c6a1ef50fc65b07e9a8a6ad8a60fc2c1cb11d741f8400823c419220a910b4887a44132209170e8b87e5c2cae17570f8b82af4e7de16f905fc857e4182e0b61354b9bf9c132e6c630ecb5cfbeedde1d970a8282d84125a7ebb178e8a3746162614f0f548265c92de081d04258312c18a60a530a7987a2c101a60290451825e4dfcd76ef84c696bbc132e150505b094bbab5df081d06258294c3d164016a977d265c2c2e15c30b4b879b43fda278104265d3befede50ef0583903bc192209170e8b87e5c2cae476ea877c2c9c2eae40efad5b9ae3afedf17e70afb87bdc2fee1d770bbb91dbacedf4cd30fbb51dbe160e696f12359b5bc2df217c5051287fe417f215f905f39f55adadf1db13cb79059cb56e51db0ae193c22f2df0be7332985a5ad2df0aa72fa7525be48d6293ab8b7c2954160e546f2d379e9bc3ff208672b37891ac5835566fa06985e5cd59e2036bd37d71bce4dd5a6f841b85adc18ee7f52b937c7ffc197e155704d7820fc91a55c6fa0679fd3caec617af2669551be3ffe4caf2437820dc135e57630bd7521be3ffe59af0af3830dc2d6e1eb70edb85edc18ee0a770f3b87b5cf41a5b4f30c49e2f4103a0cbd0bec8741463961e5306259a14c13160a530fa98242cd35e172d0b9b566bec35e34a6b4d7c27948dba262b043e98b3ac35f40cf2bb19fd3c19ae5b4f30c49e2f4103a31cb0f298312c15160b8b05298242c855e62290f2f50abe10021e5f0f3683254b19d4caf8400823c43ffe1f23381783244152216910f48826442de21ef104438579c122e1d170fcb8595c2aae0b570bab82f9c4d1e17d904cb958bc3b2e15050b1696c24bb6216a1148f9db3c6c2a28dd128d9328418326e190ff3827245e2e08170f548305c2d0a16170aa282fe4d239562f84c68c72c48d60bdd0a82910bc17f215f9060b8585cb85e16a13b44570bef7ae785704b2826942f4a392b148f510beaea61da327e79a0be888a22cd0ff65c0beb39e0c1d25e79aadcef9e1d2eafe7c26942f4a392aa7e7c763486ad77cf8f36832543fda0a4b0f2987fcc17ba4356a5e7c200411e21ead101b95c2410960c4b06298294c2f3e085304859c484fb065d1cace7c5b9cbd9d69cfbb678d85451ba0c19050c9b86491c64f48af67c5d9c10ce5f4ea767c2f74dc5176cf8b169b93ce36166cf99af9a38c2c3621ed3c6e5ab3e10960c5304299a5b4515562cf8400823c413ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e675830fe6842acdd061f4c085c1c2d4e68c90eb3701862c2a9fa1055eaae837f43161b10f691f0b3f4315a73b39ab8843bba2b010bdd828ac15b60b2d2786ac684581209d50bd390dfc112a8ba105b37ae864a16caa0d5d0c5414f34dcba18eba9c5bb17431fff236d8b7bc2a960b4b06298794c2ae60c8b0ac58252c1196088b047aa3e0416ea0a6304c28260c3cda76b16cd085e3410724bd2c2d0c2cb56341f9a18aba8d7acab25d9a196f78570c2a960c5306458562c7dadf1a184ba96e7b63431e05313b94154f57e3d151eaf70686146a5b9f0eba99dbb7d432deb7be077a87ef82b2a0cf50d554c17da5e53635082f143c2609630f4189d7c3ca61dcb296971a87b54209630bb685f74668ddaa18ec287a0c2fba269f0ed172a863e461ee77150a4203654317070673b8a8325431ff92fe978a8779421ff90b53976b5f943d3210ad36f2862d4e9ca0ee50da5b4749d9ca1dc508599410ca5dad1af58559dc40255930bee8768c2b46158375909dd1c16cdb8a1d590b4c843bba0c010ad38559c6bd6e2012ac98768c2b461e6775908560cff0a2b011f1d82d9c3ace17bb053d830b42c2a0a2b0f95879ac2dd60adb0b95827542f2a1d812fbc93c343b4a2d12f590c79b4d05dab218b3385c1c2d4e0c670fb3a4c83a6430ce9702064c876c428d210bb38299d9a421ea705538569c3cce35eb34b68da3b9a430ce947e06348614aaafc1053385d9d62428e2104b385dd4738680210ad382d9c3ace78bd040e9794c3ca6775328a96c4871c420b2d57108313c3c0a3d151604965a417aa17d528328d89ca2cdae218bba8e70ce9918e21851a87a9cb73db6218b1cabf05ff820a676840b4884154e1ea70ad38799cbfa677930eb382d9ccbb6162d24759f56ba44317751ce182004e992802172108232415921f37059b9e2f4103a1e530425823cc16960c5304659717bc843f82105f38265c17063b5efc10d0b4c39ee0af705c19e2f48db6081d0f298212c3ae608f305a58314c134608cb674060086125a7a02ffe0c5bdc406e0a4b0f298760c4ebdafc1867485d9d1f830aa75bc07df062d421fff75e08540c2cc61e630e9385c9c3eae1f3f065f85f65d881ebc18fffa5b0417d2aec161e08591c2a2e16af04d7876bdfd81c3c18fff8299d8b820abf04938549c3aae0bb7041f874fc167ee5c110448c004c089e5c18fffae5042a3dc5c1855eba7043ec20a870fe38589dec81e9c18583b47043bce08570f2b8255dcc81d1c1e0e0821dc147e173f7d2070707bd8217df7f60ca47c9b620a7aef60fb1042d7a15b77e206bb06159a17cd05e698f9c60060abd1b8165b063ffea34165a0b9305d582151704d7876bc2fb2d8c0f560e4b043e0e1de7058b8215c3caecc41054b64b062a0a0b6153a094a24ae120a677fa085f65b182173f0fff82c9c10ee0a3f055f8267cb24e659ef260c5c14148e1fd70617832bc3d5eac40ec60c318c2a0a0b6153a0abd0414ce52892b84bfd052e8216bd05b1856dca91e169effa0c7ffc176e0c3f0e9f9fadc3d3daf41862385f5c3f9e0aaf0497932bc2c5d9741a94495c25c081a7418be68273410de0a1f0ba3858bc3c3e1e372fa785fbb96831f6105438591c3a8e1fc70b13b3104198da341851a8319d0a8217cd05e698f9c2fb254077aa0ad50416c21f46faa0c2d84112db5418631a95042b7a295b048f695063ece99811e2d61506160ed9411a536e50740820c5eeca0c5f65b48208670533a3904195a1fc7042b832dc147e20374cc08212c14960a1f06298794c10a61ff305ee9b8a42f3d8e418b83b5903ec831f47502085b1bac831ee70b53bb103cc83fa4176208225d40821e96fd20c2c7d4082165eed20c5af43c4e09570adb85abc39de17df1a65830ac145608fb18d585dd53882091efe20c2af4123e17cd4e20e810410bdec418633b81035883152f6620dfefcb73d8c418b7c82fe42bf20b8f3a8b8333bc8830c0105fc857e4171e0ccf1ad59cf6c2c361e1b0515878ac18b61f9b3b1f859a411621778f020c7d9d6f01a04185eea020380830c0105f587f6c156a16b50ebe859f4118216a8e7c0cdf2c19158f8184b185b0c4081b7818533ad604159a08e743c085414f5fd8781855eb2e0489be09cd05e687cdd0b020b36e5c0dd9cc3e461d930fe682734179a3c5b05b085414f9528d8156c0904dc113e8581064f6b6062bbe69cf046f636062eea50652e296d607f10216e72ed59d9cc3e461ea77cc0616062a0a417efcc0c239ddd020a3532cf666064112e9819f25953535303474f04007260610021f8133e17c60611e21e6d2a2f9b0a42d061f1d1bb78ed24178a15f1383185444b105ee818a82ada0412cdce818ae1820e4153a5c5edb40f82042eea0abd05b093c34f6fe39c33a6482d9c3ace15671f65820743cda1e5304258312c16960c5305298232c2b96b4812a2f9b0a43d061f1d1bb7892cc3b0a17a72dc78769b69030bf90afc85e9c8d5a1fa73a8b887b42c35f881852a85b9c11cee0812ed5ac20489be576330d78567b61031f236840c7a9d21035b9f04b3782062a0a4aff2ed5afc030103618928949b8a37e0346ff2bff85b9c3d4e76730f918799d360216a11a6585cac3e560a7b148f8d15c2ace623d289493b3b36030c010a78aa4042dea9501148f85eec3f76087b053d828ac3c56152b0f95879ac2c360a5b047585cadca020bf90afc85e9d60021fa6ca80f1405ca0315675280dd76c9075c5018600853c418c60bf90afc85e9d84021fa6d480c759d2c02e10105fc857e42f4eb6010fd378407c402ce010fd38c47c2f4e0bdd0ad18570c16ce162d32d6738076c0217a705ee91b6b6c0335ab490091e7b2c031ddd148f976c42c5a0b671f658794c16968a010ad191b6c2b86b200c500c2fe42bf2b2018bd391e7c3f4d92018b169b863c403154b178782d2b840335ab3c2b9c67ccd8e0ab10b0d8246c1456152b061585dac2ef61ffb0e7d8b8845e9e65c70f6882b443a460b230ec0858243ec60b1d0b34972244549b001bc2f82ac45e9e) (ReplayFast.packedGroup 6 0xf4310f918764c12cef1a10ab3758c7e8621d935918798c7e8621d930f24875243a4a17251bc8820cc14660c530f29832cda462b231bfdf8259ba463f4310ec9bb0c4864e54c922649ae3c2d42152f42d08313bd863f4310f918764d4f220966fa18c2c1dc86234a6ea18d884c13dabbd0f218eaf4414aa09e70fc987d9c134e57630f24825242a921d250b928339c3dce0c6705538219c2cced7d1058287a9c14ce16a70bb3bbd446f221ecd1165828cc3ca66f4eebe8c2c14bb5a9dd10b8385a9c3ace4d490ad36ef46d2da1fdd0af49db643bd1abd184d387d9c13ce0ce70633b8f442e5aa3d0f1e8e77443acda3d18f738799c117a17070b538599cc1499dd18b7abbb44159a0bcd0b66877343ffe0ae704d39d9cc3c921d250b928339c18ce1f670b538dda43f26b1d1058f87d1dbda1b1d1d0e8822f410ca1ee73349687463dce37690fc9822f4160a6852ef68c307c160a5212f768e3b443b2608a523c763b4610ce1767666885be43a4a34a70f73bb344134e08e704f387fe4154e5dad063382c1c2e0e0ce70b5385b9c2ccec2d10f3abf28385a39cd12b3f8259bf9a30abd72208f4ad18819cd1851abfc43d9a31f2304d395d8b99a3c7910f24825242a921d490f1285c942dce9d5104d387ffc15ce0a670f538339c154eaf510fb38b7ac3dce1707063385a9c2cce09e70f3387e4c160a08bd20318942bdea3759304786bd4611e21f670b8387b9c160e0c670b538599c13ce15f10fc982c1410660a3306298794c1096165369a88799cbfc6c350e9a8c7cb481c615676bc882d9b86a315a7065e9370c45eed7910ab36754611ce1fff05738269c10020aa76a28879d552a20b6504728251c3c0223ef04198314c19a6168b2de46a546160e08f10af8820cc1466163306298794c3aa61f0b0aa58272c3d9616670673a99442a6e1fff149d82f7416ea0a352fa78560ce64da65184ba855d43d4e433b149d976b43bba17070fb387b9c18ce16a70ad38259c3cce4c070a82afe84f6fed311050c82d9c1392158304d18570cd0421fa71a4485e9ba8a31567053387a9c19ce17070b33823c43ece1ee705838319c2d4e15f10419858cc86760c530ea9976b42b4e084b0aa58272c3d9615054bc88259cffb6d7910f33965a4f6fe0b66ebc8c79b42bd99791851a9ac9cbe9da79185839763b8f230aa70f7385b9c3d4e478f0f918239d9721ab91e9888cf2397239e914ec8879d4160e0a6759888319c134e34a70673976b45ebebf1112856764614ce156705838200411e28e2130c4b3e04f0e2246b040e9380c6c96084b06258314c14a608d304198302c161608cb0ae587f55e3022b495f48aa60417820b6d29316fa461002c981058067a46160e0a671a53bc245192209a765488339d0d2208f72aa98942c10398691d54885dd5d52214f7528087ddbd52392a12cb46aa4618cedf10e548c33a419ce14f10b33b0a45b9220a0963888331b85231e75063385c1c2d4ed320ee48c5a9dd8821e750633b1c444a158c91851aa3885974209752fa782635112216c70a7b854143a6e1e970b378339c3f3e0b2f24b36224686766eb6f848c336417b215d92ed68769d3d420ba6e048dd324165a2e28ff88c7a9d7e230a676f88c599d8e2216f90ffc8569c3ecedea10b8396ae4157a0b610b53ad2038e23b2610b7aa8c443ece8b112fe98b7adef82a5010a7b62c463cced311130b6cc469b92d3e0e988c5cadd3021f2b3c4768c475a22ed1104138315c2c3ec2612fe987bdbda235ab959506b44614aa9be10eee82af456021d3d051e85eec3f76087b063d829ec14561e2b0a9582cac3e561e6b05f582b6c3fb60afb050d823ac17b6153b0b9585c1c2b4e4dc92aa9820743ece0c355b0897d1597c1b6118600853c5f42215910ec882e5c125a3612fd08c200418021cf5278682d9c125a269d043f9c7142f4e0cc30fd382e0c18fe2def13af85ffc2a961d4b0f2982ffc18a60a530505877fc19161e8b0fea857fc569217bf04ff87efc3dfe16ff057f873fc29fe08ff0fbf82dfc2afe87e104ea85e543b021f6905c082c0417521dbf0b3f879fc12fe0a7f0ebf85dfc177e1d9d0adf822a411821d7d0f5a61f8618021ee5048a96b6c18199be18b83a77843ece8be0e5f0c7ffde7c18be19ce1b8f83e7c30b7537298222ba7c330950bee8976bc7c316a70ad39554d7bc2802105b36f78617da1e6d0ab3677862d4e14f10631a4784175a39c35fd0ba6050bc2087b0a9582f6c186985e1d770a678414ca2d5b4a706678618320a19061a8a25c41b60b1d0b9a827742ba991e1d0f087d9dd301a1e18a788318da9c209ad1ce1afe8565c2cee15770c581478adcee1fb7085414cd9df6e1f570829946c020c19050c87fec512e0a2b058e82fac13bab8e10aea7ab8729c20a2b0ffd8f1242a0a3596d970c318c15da17bb043d828ac2a560b5b04dd823ec180e360121248780c2ac60c9306368541441d9d4e18a82bc38329c30beb047d8986c5076b8e165308cf1b71c30c010f0a82454163a1d810b54825a41031f0e1c0709c325c1c21f6733677838610f6152b06038b16b01c3ee6156b085eec10f60a2b0a9582eac3cd60beb0b0d82b6c11f608eb0603830641432289745308300429e209150ec085aa49f921f2151b08240c136a36010bf88204346c30c630fb3890bcaf0a1e0306498e4ac2d722f4ed6b0fe58414560beb0b0d82b6c18320a1939ed8a25c2d52091560207e586180289610f0a82454163a1d8170b093f2312c30ab50b5a859f4163aa16170b0c7d9d7f41a16186008306414322ab104ee87b7411825a8ef730c7f6c10760c3b0515878ac2a5617bb0f0d85b6c29f61feb060c82864e7b628970b5482c74122aca61e9308575314c315d51b73b010364c31f6741307498613ba0cdd1858829943c05c261ad6eb4c8304c3d4610b83bb1842b4e5ab96f507b18614aa15a7055e8759c2d4e998160307518790c21707523079186f392dca0d230fc18414aa2b01053d87cac2e5616a70eb38cf2580c1c8619ce1b4185e0c3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa5549586a1c7e8621d93703882b342c5a1e6737b382d9bc0e3f4311e2d8569de8621d930b33854143cce492737b382f743f4e0b67344785a845bd66e290ab369ec610cec7b18ed882cb555620cd90b3287a94174a08650bec82f642bb2b2b1047387a9c2ece0b070b738299c154ef4310f918764d9b62c09144d8736c7e8621f230ec985a8467920c2b0b15874ac14561e2b059582b6c14b60b9b78d8a06c42eea89b1bf5b8259be363f4310e928de44fa025dad05198794c58bd81b1df58976b3fd637eb7047b6fac7e8621ff93e808b17c3ca60a4b5d58858543daae6b17958976ebcd63f4310ec982d9c2ace09cd2fa26eac7e8621f230ec99a39c12cdaab1858387a9c154e92b0f958c57448609b2b195808ad1c581192b184738299c2ece16e74298828d42eeac7310596bd2c55722ae21055e8569be96314f10631bd0c43b261f050442832143aee0abd0a8282d84e99249777e6898a3c15b615db0f9782e3c14561f2b04e6830ac2f761d1b1cad9238c61620a19050782a3c5e2e1685056c8333c2b861545134f93c238e63f4310ffcb4cc418ce9dd17a1887c8c3b26b2610566827349e1a8d30e998fd0c43c9217251bc8820cc14660c530f29832cdea620acd04e68319d1a636b7f05b37d4c7e8621d932264953242d420c6742d085e9b0a63f4310ec9a78c43ceaf1310ea4bb0c412ce7fbf20777c4c7e8621f230ec9ab105a64281313fdf965a30263f4310f918764c8ede5968cf18f98c5ac62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x166768b8b35c5b6e208650becbfac3b6e39dd17a1887c8c3b26166771b8a55c4b11e089f53d885fbbc6e3f4310f918764c2cce17cd65d0823dda642bea10f3abae839ae3f4310674a55c414aa17cd231d655c7e8621f230ec9ae5c54e82c1a10bf76e5c73ba2f4310f918764c2ccea7b1044f9fefde3421d9ee8b8c599d82e20a5553d8b8f4382e3f671066c85f642b4ef4310ffc8799de8621d930be6b9183ece3f4310ec9a99c43cce17cd5830699c62cceba710fbb96ae5a641ba71fa1887c8c3b2616670be6a73443ceab5810ad36c9c63c921d250b928de4410660a330b198314c3ca61d53065982fcc2ca61ecb0b53b8f4419ce1ee77c38b50c4134e166763d88799bf0e35dad04d38599d50e2) (ReplayFast.packedGroup 1 0x1ea705338219c694e1f67047385b9c2ece0c67407885c1c154e0b075938603c6154e0b071a5387d9c2e0e0c6704d385a9c3dce0ce77a1887c8c3b26))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b50 : f 50 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 99, 101, 123, 144, 153, 193, 206, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| neg 76 ||| neg 96 ||| pos 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 101 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h101 : (2 ^ 101 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h99, h101, h123, h144, h153, h193, h206, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 101/2=50 by decide, show 101%2=1 by decide] at ek; simp [b50] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b50 b61 b72 b76 b96 b103 b113


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x31583ffa0f2d0b96039683ff617fc07fd0dfe82ff00ff70efe06fe857f40bf833fa09fd807f07bf41dfa16fc06fde092c1afd057e878b00bf439fb067e0b16813f431f811fb803f07df41efa177c077d0dbec16f806fa1d7d06be0abef815f065f4085a182c097d00bec3cf8005a1fcd07e60be6e07cc1bcd05e680f3077341b9b02e60ce6807341cf81d9bc0d98159a0ccd0b3e02668633608cc00cd03a686d302d370ea606a6855340a980cfa194d8253079341c9a164c1a7df81930693414fa027c0a4d0126c3898189a044d0c260026e1f8c0f8d0bc681e300e343b1b06c60ac6871f41318031bc1d182d1a068d01460e4681236088c0c7d0f8683c301c370d86058680c343a1808fa0d0d8143024343c1a0e0c160df03060d06828340418381a0c0d81030203430fa000c1ff5c1fe82fea087d003e0fde877d60fbc0df50afa817d067d7827d007d43dea0ef417bd037ac35e805ea0cf503de0ddee0bbc18f501de876f03dd41b7b03ba0dba80dd41ae82b7bf815d025d40b7a06741a75053ac04e838ea0c750c3a043ae00741fb50bda81ed066f4137b05da01da876d41b680b6bc3368136a01b50f5a00de83ad616b406b50d5a80ad072d7065a025a862d411683d7a1f3585cd06cd4166a03341d35f075e0b5e814d40d78357a0135878d02af4057a1cbc0cbdc0978317a08bd005e0f9e83cf6173c073d0d9e82cf00cf7874f034f40a7a193c093d009ec1c682c6a06350d1a011ae1c3404350c1a800d07f541fab03ea0dea80f541ba82babf02ea0cea8275403a83daa0ed5878f01b5435aa0ad41cd5c1c7811aa00d50faa07aa858f6063c175503aa86d502d5780d5075541aaa155405550caac12a802aa1e55072a0b2ae06541a55052a80950715418ab022a0c2a82154347800abe1f940f950bca81e506e54172b01ca0eca836542b280b2b8265006543d2a16940695054ac0528392a0c95024a0c4af044a078a86c541628062a1d15828f008f40a2a19140915c02283c2a0e150d0a050ac3878187a1c15060a020aff021e0c0a8205400283fca0fe585f901f9437ca0be41de5c1bc82bca05e50c1e00f2820f61ee40ee50b7281b906b9782b900b94007a1ce40ce50272c31c811ca00e50fb207b2e176407650db282d900d943acb0fee07ee835942fb80acbe19641e65073285990199434cb0532013281f7438c818cb81190619410ca00641fa507d2c2f480f4a1ba505d20deef05ee01ee876941b482b4a19a58269077741d4a16a40dddc3548154a02a50e5206528629608a415dd005287c903c97e1724072502ee86c902c94064b0e920692814943248124b8789038942c4a19dc09dd00eec0c48344a02250e120612f0c1204128009407883dba0edd8771037140b8a19c409c5c2db8038a16c505620162873160cc418c50462803107d17c1e882e8a1b4505a201a2875160d4405450ca28251005170f220722859140c88348a024581b707114188a1adc0445e18440845002283e105e140f0b0dc2056e82e1407083b0b80b7036142b0a058401850f42c1d082d0a068501420e42fe0c841885004287c103c142e0b03820e6e86c14160819bb813700c143a0a0d0405050c82c31b8120a01050f020702f0b020302868141408040a1c05830101014300a08040005c3ff01ff208dd0bfc03fc86fe60bf803f90efc8037037e7c2bf00bf219f904fc00fc87be60ef816f9037c86be02be7017c0e7c833e409f03eba18f9823e03d7401f21f78175de075c1b5d07bc85de01de436f305bc01bc82d743af01af3855e015e406ba19781d5d04bcc02f03cf20e790b3c033cfc34f014f21c79063c043c835761fb80fb90bdc81ee02ee701dc0edc836e433701372155d806e07ae41d7206b8055de195c095d00ae879702ae405730e5c065c862e411700173839707ce42cba065c1a5d0b9cc0e70367203390c9c009cf878e038e42c7206381a39051cc047038720c39021c0c1ce0a5c003907ec85f601f6404bb0e2e0dec8317407b03bb3c1bb02bb205d90cec04ec807661ed80ed9036c86b602b67016c0e6c8336409b031b3046c006c8117430b83eb3fe0f58175903ac86d602d6406b30eac06ac855640ab032b382560056410ba005c0e590b2cc0cb034b21f9d052c012cf0e2c062c8116430b010b2005987e603e642f3207981b99c173007321d9906cc0acc816660f9c179d0ccc826601e77c37383d320e9905ce0b4c81a661a980a990e4c8326012670c4c004c87c641e302e32071986c602c64073a03181d19e0d1805190c8c8246004643c33070c0b0c8186434303b3b836700864383204181819040cc00302b3a0fe90bf403f4fc37d007d21de906f40af4817a619e809e902ce86670267700ce077485ba43d380dd20ae983a705a7405d21ce80ce9e04e818e9047481a705da40ed30d4e054e86da406d03ad3835a055a40ad21968096900b4c3cd0053a0e690b340334f869a029a404d21c680c690c34c10d0393a0c9d03d401d4e0da815a902d4866a0127413530c4e00d483aa42d503553c1550113a02a90e540654862a6009c1f1d039486ca02ca701940e94834a41e3812520129878a038a42c5206281a29fc2e380e3a0c2902140c14800a61fc80fc90be481f206f2705e401e4877241b902b9205c986720272403921ec80ec9e16c806c90d6482b200b2419930d8e026487d241638063b85d201d2436920b4803490e8ec1a380a3a191d0ca404a4f8052079241c9216480649048ec023834920a4901240e24e0c4804490c248212001243f130f0e070e858740f100c3bc343837120b89050e0ec4836261588198904c4808707077060e00c487a240838303a168981a206a24151202880c89f8122022240112081c0f090b84c0e1036120b0901840e84e0d0805090c848242078241c130b0403048282400380413c3810181204090c04040487fc60ff017f103f886fc02fc701f806f8857c40be033e209f1807c07bc41de216f01af1f01780e78833c409e031e208f1803c07dc42ee207701b71c16e006e21d7106b80ab8815c619701fed04b8805c079c7839c059c40ce21a700a710138c38e018e204710c380438e00701fb107d885ec01ec61bb00bb107f680ec076c7f836c05fb42b6219b001b10758c0fd837da06b10d580558e02b01cb105f6832c012c407db0c580458802c43e601e63c2e600e621b3105980ef6837b60d3019310498804c078c70af602f6838c42c600c6219ed868c028c413da023001edf0f760776800c43fa01fa216ed85f401f4437a20bd006edc07a03ba20dd10ae802e88674609d001d10f6883b401b4786b402b4405a21cd00cd10d76c09a031a20aed006807a8e175007510da880d400bb43aa306a80aa88154432a03ca3f07280e76859440ca034a20a5180940714418a204501851c10a000a21f9107c803c8833b604ec1b9105c8863b00e478364023b401da0590199100c8c1d203eda06910d480548e02901c91064883db01244112300480f8883c442e200e23e1b100b110688814405db4322304880088878441c202c23818401db434220a1002110e08c18200822181104080db6f05b6000883f842fc00fc2036d80f8077841bc205e019e1c13c003c21d6d06b60770c2dc02ada06e10d700570fe02e01ce1067081380638411c302b60070865b43ec012db83d805d8402da07601b6105b0c3ac01ac21e6d02b00736f0cb004b0805842cd83cc20e6185980698414c202601ba1c17400742066d0d360ed0829b6026c1c6d0636811b01687c33401342186d0550043683286006c18a10450802807c8707900b9087eb41f582f5a07ad81c806484124201201621e06201bad0d10828800884384306100210860841040004387f001f0437820bc01dc106e0c2b800b8219c104e000e0fc1d802d8206c10d6005d680eb61cc00cc102608630023070ed606d683d042b580b5a19ad826b05d04035a1eac0b41e0d401e410756819005ab4348305200356809043880188381100610410821aac00410fc0c1f002f0207810dc005c0f80e0076041b02158005810cc0c130003021e8107400b40e06801a81054080a0072041903024005568620411000103c3e00055a0f010b80038086c060b0003010e808240072b70f000700832b42c000c030d0002568600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcb06158276c2fb61d3b04ba824b4101923c992e4828227b931fc9060c4b7263b0635c98ae185bb24b9309330a9985a4c3b2616b30539823a4163136c9855885b94197a1d830b8e820342c1a1dc90ae4893263de215509c64c2ac42b5a09090f564832614f61e7b0fe5858ac19f61f7b19104ad261756086b0fe5854ac16f609fb1b904952610ea319115444a5263eaa17550b728b1427c930c7d067e4b9263a9a1e569b24c2e6418b216590f2c85a943c4a0b250f928301c174e1e270f9389e2260931e2b047d481261946163917c4c5dec6f130c2b0f8d49e2665a23e311f444ae263b7a15e3044c826d42a861629050a4962619620b050b828ab8263130843067148626160a0c249f44cec24561236899d448309a4d1308f50eb14ea263c9a09a69544c21d4491132899644875343c9a099e9644c555c2c9a16d69244c7d542eaa0ce516284c22614b6095b0fe5878ac19f608fb1b904ec263d120c269584ce4245a113309853187e0c105a0ce29684c309c3a9a16669284c25245b61390994f08d74472422d911ee882dec2ef615b504be87f2c18560c9b067d82fec3e361da7180487a9a50130a2d06714c026184e1727040387de43f8e3bf093f8c264c2da53bf186588289c2f4e0c6704538549c124e16a71278822b47ea2174b046582b2c1926099305c987f4c2e661e930be982ec4160a2e709278c32c44b62174b0fa58232c15960c930b498264c17261fd30b9982e2c12661e930be9821b42d8a1dc518b8cb9c417620a1118384b9c6100216e10bb885a44132209310f488749c3c0217830b14854e414921fa89838c2004141217510fa8823443c621e010593879243b86087916d8c30a43f5135b18ff082fc24b630cb11d88884c41716178b04258324c2d260b930ae9878cc10e61db30f65877cc51620bb105088c2c2516316e11a984c2c6108a0c25050485c142ea208d104d182c9c3b7a1dc3043c830a411313531858283094188a09a30b9e8dc4242633b111a684f8c618020ab10f888224415221fb104b3875343c9a1e97050b8d7447ba2392105bd85dec3f960c2b0fed8a9442dca16ed04e1858543b193dd1843a882425ba3095b0baa4d74614b6095b0fe5878ac19f608fb19104fb461816150b0ba58235413461dbd0f5a4cb462b4e0a4d06134f3462ee208510f004d34672420b7b0fe5833ec17f620d184368fd461546152d0f968268c2cc60a6319a8c5b0c182523519f088765a7aa30ad5053d87f2c3ab52551865882024195a1f3104d18b28419a52e519a288b6426ca30cfb0f3d88c0274a31e2b04f54a9462fb61d3b1870489467cc23c51998887da258a316150b764d1463cb6155b0b15854ac3cf615eb1ab04fe463d223be097c8c54f412061d6293c8c92443cf53b9185e185ef4182533918f828758a472308010bd2859d25b23174d0faa830042e9a2a9094c8c2b9415013191852d8796c7d231fcb0b15833ec3cf638909d48c7d5455232b611948c7b941501229186498334a792316d10f004b2462c561e5a9a48c79643c4d24918b1587baa712309fd1f4087bf26123174d1048c23943ea93f118b768bc463d920a809b88c2fa4103a1d629d88c584c3c2609a29988c3004199208c91688c5bb415520a809288c30047cc21f69045482b2415013e118600821843f420a809308c2ac4154615ad0ffc8201410e20a7104c48269248230ccd12f04e0463fe609950ef685a5240230c010540831846fc317cb0fe585caa77c30b310458825e43ba123e1846e875742dd92de1900082a026bc330a1067a4978612562e0114f0c5f2c14561fcb0b1582dec2df632209370c7f2c75c30b7b04514ab86176232e184d185f4c17260aca9670c30047cc21f2105548a88416a930e18551856b477813f618f2c8f9843ed21efd0f648858256c317550faa8245454413d618575829ec6ac309fd0f7e8e5867cc21f690a8e885863b3a16ec9f30c79642ed12e618baa87d543dfa09fd0ace824742dd922618fe5829ea78c30a7b0f3d87f2c2c561f3b067d87dec6b8120618be5828ac12561fcb0b15854ac16f616fb0b5d8d7027b430b7b0b7d85aec6e4125a18bf987fcc53430c9304c98574c3f162ea185368da8619620a890b4482ec255431f2d04d14ca8614da15d51ec085e2a59430c930ba54d28615461de30bf18563251431d930ea54c286191616930bc54fc863e8a09a49790c5a4c19153721909082a8a4e430a5b1d90c7f2c19f52b218f9d832ec3f96162b05bd85bec5d81252184c18338a72430ca304518760c4a81212186518228c2d8609c31310c298c3d0616ec9510c5b942dd9322185518328c114609830ec1890866f020a629c10c2a8c13061f630486480864b820aa29fe0c26ec2e392fc186518228c3b0624409de0c30342c1a1763049648f06108a0bb09ee0c58ac14552dc18f7282d526b832a4105514970614f61e7b0fe5858ac19f61f7b1760c328c114609831ea04eb0615461f3b065d87f2c2c560a7b05bd85bec19fa0ca304518260c44813f418551829ec3cf61fcb0b1587cec19f61f7b1c204f5062d860a6296a0c5bb46a8309c3042e49506138616ec9ca0c22f42dd9294184c185af419460b7b0fe5877ac3c360ae904cc4a90611463c411120c778c14c53c4186518228c3d06244184ce85bb270830ca310208c10616c60a629020c328c11461e1d1bc0c2b0c2dd927818b4282e34102609a499c0c21742dd92381865e85bb27b0316930b054b6063c3a1e389ac0c284417612581855182694191208e30bf18298a7d030aa3045e82af4720126818b318298a750309fd1a4087bf265031f21043c48a0617160c930a854b206157a0a629a40c2a8c3f7a087d0b768c2063e7a0a629040c78142c920be89780c27f43dfa0cbd1d80c7ef42dd92b01866e82d742dd923018551827f43dfa0cbd0b5e8e4062dda17bd05314c406180208c906648e0025c03152b0b5d4d80615461d130b898298a54030c010fb485da411920cc90b9487ca4700316ed1400c2a04600316bb1000c54ac1255) (ReplayFast.packedGroup 6 0x310092dac224c3d260c9304c987bcc119630d4975ac32a42b860bb8935ac547410513ab58ad6827f42e3a16e5063a4f2d62f760a7b05bd833f419461d8304de4c2d659221e7a905ac30042b3215210f4c4dcd62d561e1b048885662566b17330f998324c2d26167305b9894d62ab21ed89c9ac780419260892989ac328c114609830f618298a6c6b0ce30531498d63ac6178b0b4987b2a646b0cfb0b7d87f2c2c560b7b065d8e8a2706b0ca304518c8843b060cfb0b7687f2c2f3a0aeb1f304af5613462ca105c548f563bb21d7305b98324c2d26174b04f98c35263ab0a2905c28ab527dab0cfd0bde85bb43b0609e50b8e4ab563c0a16490fd48f3562e6608b306498264c2e9615f3186acec44184920d58fff89d542bee1edd0bbb49d563ffe09dd0eee823ba66ab08a906548fc427aab360104fe4b5562c560cba9aaac7f5c3b8608b69caacbb643ef529558fe587f6a62ab080106588224c2ba61e330e99821cc2a16164b0ba582f2c5e2a178b042585a4c17261db30b05877cc4d2a0bb105828b25413461f2d0622876f42bc60c2504da82264153a08210e9c854a43c020b3d1c0a49a56115a084512d28e25413461705164ac5cf417d20c1d041a4e2563b7a15e304da82264161a23a4978ac29b4562a23e50e96821b2562b0cb10436822b43e5a0bb104d1896242e7a22150ec98782c106a1f750bba85dc43ac6163305c98772a442b0a330ae589a242ee134158f3c82e141849381584008792417d217b30fd98764c17260a33048585dc467cb0841041a48f9675ca08c506228268c2e7a3765041a8fb943fda1d629f72c572c3b2617b3060e82fa275cb0cb119d282ec4160a086d0f968268c2e7a3a6516b285a4c3b160b4d1eb28dd963c16090b0ec982e4c2b961fb31b884f5963cca083496b2c2d4c10661db30b0587b2c2ee20be9041a8758c14820ad905284e9967f4a17710519858cc3b260b930bd98782c3b960be9041a828743ac53fa58a988309413e616930ed987b2c6e2133a58456821b2474b0cb90b4e8230a5b4b0aeb0495894424b4b08ad05044e6963b521f270400832c46a0a1659055285a943c4a0b2519e28304414221fc704938d8943b8a1fc51d8885d2c11960acb06498264c17261fd30b99856cc3d2617d30f0082ec43c920ae104f485dc43a3209810fd44d896184e34051b8287de44bc2364918448e4845b220a6d05bd825f417161fcb06498326c19f60bfb0ba58fd444b6133c58fe382a8c670a09130fe28ec442cce174b046582b2c184e25e106498264c17260cd305c587a4c2fa62785159082a8c6c922b4918448e4845b2208b10f9882dec2ef60b7d04be85d443f960c2b0b55859ac19f60bfb0efd8e91414c616c30609899162a5a17ac9d22c200419620ab104c18338c145a17ad04b8854b4115a0c8905d8854443d2216c10f0049e1610020aa104d087802670b0cb11b828d92414da0b8b0bc58212c1926169305c98309c680a09270ae9878cc10e6174b0ed987b2c3be61f791c908a2c416f60bb10fe5822b4193630b09b82c2a8c3e760cbb0fe5858ac16f616fb17608d0126a0b1fc710824941614520b85055c4a4163f86154517ac48416500a0a2b0495858ac2a5616fb0b5d8d80453c234051602c244c2ccd34058b338309c11f223b89402cd7e414261f131b00833ec2df61fcb0b158296c197616670613823e4427135f985518eee42cce2021163c8e4845692308905bd85dec3ef62949061387f2c1856162b0595876ac3bd6151b04cd87f6c167615bb043d833ec17f6176b060d87c6c2fb61d3b04dd87eec3bf60b9b0b748f064182225990ad18d664130616ed0b0a8270c5b823558963cc2a8c3e760cbb1d6087f2c2c560b7b0b7d8228c194616c318204eee618460913047c8f6e247731d4d1adc4f6e65a120c271adccb8e4467208ad0422831b417161f8b04258324c13260b930f19821cc17e6150b0b2585d2c1796154b0ef98282457120c2504688268c12c609230b1182974198523399b6c829b42c520aa10fc58264c11661e5d0534484e63a9a2639171cc3044142236d8931cc300465d216c10f0a8db6416aa08ad042285b9418da16ed05c587e2c3e3a0c9304c9878cc10e60bf30a858592c2e960bcb0aa582824571208d106618268c12061622976cc58ac3cf536d98400832c43a9a0a6d05c587e2c19260993044987d4c2ba616d30f0082ec413423f9097accee44171a08790f0a826a256b31d4d06134cd663f8e0c0704538319c52b13559860082ac42b5a3f9894acc300415620aa30ad687a9c3e4e16e906138f064182225990ad18260c6b3216ed0b0a8270c16aa1ee51fccc2a044652097104d682614145a0b8d067182c842cfa35409accc2db44ed1259984008300415460a630b618bc642dca1d8305aa87854150216810f008224c3d260c9304c982e2c17a608cb12748ec4410d92f19860082ac42dda16150bde82d5410ba0cfd0f72826f415022329059087aa412e21d8d05ac8caa42d0a1df505fa858e411e23dc89e0cc300415463ae90ae985f4c19260b9305c582b2c7622086d0a9687cb413461663053185b0c3dda16ed0b0a8ee442f7a0b8d0aa285d1410ba0b21061849ba6179215389d74c30047cd232e9854087b9416aa16151a74c7bb42dd924e9865882ac42a5a08ad05d8855c412e2174519b449da6154615a30f9e8f92266d30c010551856b414c6092d0b618243418261f410b3e85c727cd30c01065882ac4154615ad0f0a82d542dca16ed04e188ca412e2157105d8822b4108a32a90b92833c44b5215a304c18338c135a167d05c682c8410b925a985518298c2f7a085d067e830a43d5209bd059387ba411a223c89954c3004154620a9053185ef410ba0cfd059089e04137920a98551856b42b46098504d682694171a08310fa248ca615620aa30be882e3412121f09044482ab4114209a505318767411c60cfc9d14c228c5b920ca29914c33cc3d7122298b4987d2a78532381067e4b0a65f821efc9a14c56b42dca1d83065182dec2ef6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cc30ea48ff0c120a09910bb887f4c10660c33064985a4c132616730ba582b4c13e617731d888fa0a7f870cb115618324c2ba616730ba582ec476220811045687d4460ea08c5052285e1410da09a30aac85e2c15063b030f6c4ab0e2e660a0b1c7e48b0e3f9615ba9e61c752448852cc3855882a8c3e7608bb065d82aec3f960c2b0b15878ac17b6153b0bfd87eac2df61ddb1870825c414c609750ea28c50e155a087d19a84f90e19621ee10b298794c192616930ae985d2c2f160bb11d888ce924887284318668ca0a508717330f99822cc19660c930b498264c3b260ab30b3985d2c3ca61db305b9857cc3da60ce91d888abf47d07090504c8830943a623a838b6c85ce42ab13283840087ea42cd217c105e082084125215ed15818241413221d310eec89c0e15a63b038b4982dca56070cb10fff8f80c192615d30a858292c60ea0bb10522822b472593e038b29856cc3ae61ee10f02857a456ba0ce90aac87acc132609729201c20043c020893054987a4c1926169304c98594c2e6615b3050585b2c16661eb30465833a4762224fd0ea48c3343f5216690e94857b445fa2afd8f708cbf63c0a15e8917ec32c42d6209050eb1885d249fb1d491c7ec59a43bda0834987ec200418020a010b40855243b2220110b108788478fa17330f99822cc1926169304c98574c2e961f930fc58ec4419621f650b2083384674a0bb09e3ecc3343f52166911de8324c19a61d730e98857b42bb21f390aac874a43ce61693059948ef619620aa30ae9874cc2e960bcb0e948ec443dda1f650af68a8f42c820ae106708249c176216bd045685e1411a223d50e988341415a616d304d185a4c13260ae305b987e2c14c615d9063682bec2df608b90526830ac2c5615e30ad3876ec197615bd16a04a8f63f2608530b498764c15a61f730e9887ce42bb1283d860082a8c2bf21783065182dec3f961e1b0f9d833ec690231dd1008858841842294d14a08bb7263bb0c010aa0825046db92edd85a28298a6dbb15ad0afc85e0c1946177b061587c6c2fb61d3b0a9c8e084121a0c850496483763a922b5d0fd482ce42ab1275d8efc890447c212b5d8ea487b642bda16689eaecb0143b4e08010b9387a9c184e0a2704038229c3f8e16a70b33876d43a9a0a6d067c82e2c2f161f8b064985a4c132608930ae982d4c2c1616d30aa5822c43e62219d16ce82e0467c92d9d8658859443ae208350ff6877b41245219d8400832c43b220991134ec7804753b1f5105d84aa763cba1668994ec20043c0217c118f64b2765c920a1e9a4ec581c3a9a0bc69c4ec2ac415d22d1d0acc87a6412221e090f94825a42f6216ed04d287cf42b092d1d855182d143a8a0a63048887cf4525a09989f0ec30743bda16689b0ec79143a8a241c9d0ec7cec19f63480990ec24e42a720af905ac4b0763af21f790bcb4907612e2381d85ac879442c71301d85ac85f0c18253fed8adc878e25fdb0ab10ad682ba4137a15990f0e82444121a17b104964d7b610020b8919764e7b611f21f790b6b4c7b614d221ed85f687ea27ddb165104584bbb612820a809b76c2c0c1a0a1d629d76c5ccc3a921fa89976c20043b121fa90f6b4b3b619f616fb0fe5858ac14b60cbb13d6483b672da360104fe829ec2cf61e7b0fe5830ac2c5617cb0ead8236c3cb6326c9cb6c33ec2df61efb0fe5858ac3c560a5b0fad828ac2eb6326d856a8913244db1fcb0fad4f1b610fa1fbd1a36c298c2dda386d96aa85bea50db0a7b0f3d87f2c2c561f3b0f2d89eb62dda161504aa4aeb6471a0b3499d6c7f2c2f9523ad851082a027b5b087d05a2833f4134a097b0f1585e6a635b0ad50f9a486b618021d4104f282a042dda1fbd14a64aab62c420c210b4c48ab6595a3b009e56c94b414c52cad8551822f419fa087d19844a2b63f961f3b18c8482b615d21e989f96c751412e12f2d852d87f2c3e760cfb1b008c642665b09a30f96821b27a5b0bc305314b4b619fa352d8b5e8298a4a5b0aad1dc84e4b6177a09b49496c7ca42dd9312d8be5828ac12561fcb0b15854ac14f616fb0b5d8d80478513c2d8fff8765c2cae15dd046b4e0b63f960c9a9416c20042b0209810aec4ff36192615d297e6c77dc5d9a36cc93e6c29dc3a9a099695e6c797c3a9a0b5691e6c59bc3a9a0a5696e6c300411820cc10a9c4e73615460ca304518560c7a813ecd85ac858e25d9b3e8d0b074db362e1e2f7505148233a559b3f4d05514cb3610fa0a629166c2a8c194608a30f418f502499b0a2d04b84e336193e1e4d05ab4c3362cd2089d0fd44fd363bc617e304c64dd363bf21f691ae08c12413d5334d842885dc2469b093d0fb2820d25a9b175504aa8a5342dca3b0094a6c3004184216210ecc4f9361802244d067282b9411ca0b950b7682a043cea09c3051087632489b0c0104aa82cd43c2a1e4105404fe363c2a278c97c6c7f2c3e75378d9d908d8024f1b0a81056a857841669338d845a88e3613fa3d8d846d830ac2cf5358d8540896363c2a09549cc6cec8416f5298d8fe58296a631b0c930ba58ec427d1b1df70b248313a6d1b0ab10b0482c2413492a8d9d88829b2651b0c01055882a8c2b5a15a30bde85f8c3bc61fe30b768d4346fea390d04b8824b416b2080d05e8825d465020b8c9a86c2474163a3ab49c86c3004156215ad1bfa825c4125a080d0486825d42aa217d105c6878543a420c750644827f42e4a151d051c4803615461d8304c18e4026feb0ab111fa824342de21f7104d248fd615620cf10ef8826926beb0aa306518228c5f8209830ef1832ec14c636f58b1585bea4deb15270bcc8249a55eb0aa30bf18778c17193cf58558858344992080c927ac2dec11f61fcb0f1585f2c3e76287497bac77f417fa1ffd0b878233c189e160f05c2859e43c0a16b90f6c833cc19261d7290bac32c43d26099305e98232c176209a3048287e144b693c758558855442f6216f10fb88fc8250eb09eb11284c1d6196215d30f1989694176137b584de854743ed13bb5857582dec796a1f691f308228c2f3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1efd0f5e856d42d4e3f3b8f32856525e770a7b0b3d879ec3f960c2b0b158546c3e361f7b0b1c82c8c2b860b58949dc88ec75b620da909dc2ac415460a250ea282d1412e20a6306168948244773adb1e1dc90ec58773d6b0b694d0ee407616ec921dc8dac7077099510ed85652607709c90f0c480ee3e760cbb0fe5858ac14f616fb1b0085bf267b7151b064d821e418f20af90eac4976e139215e10f0c4a76e10f20b5898edc3344176121db8400822c43e620841136dc7f043c013adb85da87a9a55b70a7b0b3d87f2c1856151b0f9d87c6c2dda15c906218c87241b726eb04494fd6e15620bab1f9689d6e180217cb0ef58786c15020ae9105a4b56e3bd61e1b05748566272b716e90b0c4a56e3d220bb098adc32c414d208b306598264c3b2615f30f698309416e208b09e2dc550418312c5b924d8300268b70ad10f004916e1926385b8669822c250b7151b064d8756417713f9b842c859246199379b8b99832cc19261d9304498574c3da6229a96cdc241419c2177092cdc25c414c616c305568304a433715590b6c4fa6e12960b4b064982e4c112615d304e988a6e1162219d0f984b26e19f208f90ecb4926e2c4209a89c4dc32143ca21538984dcf5ac2a95209b8f9d85aec3f96152b16d249c6e15460c3d051e82bf2663717cb0515824ac3f96162b0a95829ec2df616bb11804846e46d616949f0dc29b45c371f8b04c987fcc58353a1b8fff85b8c1779321b8b8d8ebac18861538960dc79942cba1594920dc20042cca32a1053682e9419aa0b8b06498302a4fd7164f067c85e5a57d70c010551821f469020a630f9d85aec3ec60b630fe5854ac17b6092b153582a024dd70c9319b54ebae15d6171b0eb4830e43e520b290b7682d6415761e2b058d4c3ae1802154104a0875a43e520b290b7682d645b01336b85c5829b246d71ff31eb5c264c5ad71f8b05364d5ae52d6154d04a685b5a52d70aef0ea68595a42d7266b05534f9ae3a8231dc9735c76d42add366b92718326a4cd7154d06134e9ae555a0c009535c300412821d4104864f1ae3ef6162b0f6d831d248d70c0106138da243a9a24cb0b338750418aa091d05ca87c4c4eba2d2b100885884184232ab0f7e829ec3cf63f410fe5858ac2c4a1e1b0f9d8796c5a9932ab8551821f469020a630f9d822ec19760b630b5e87f2c1856162b05bd8246c2fd60ca30574858942d313d2b8fbc8309a5a570cfb0b7d87f2c2c560a7b065d8ec043df93e2b85158b8ae6dea36009b15c269c2e4e0a270bd38229c18ce0c270fbc8d0ae47960a6d1c15c5b143b8a08251d88896d42e960acb064982e4c19a617d318e548f2e17161f8b06498264c112615d30b698c72e10020cb1045887cc42b220b91134e4eb2e3e760cbb0fe5858ac16f616fb1ce64d32e3c3a16ec9265c30042aea2b33053d859ec3cf61fcb0615858ac2f9616ab05d5877ac3c3609db0f9d833ec17f617db0e9d87dec7c2234811b008ec2469461ea71cb9880442d0209410ed385c9c114e0801065882ac41546308b041282b14144e0c27040387f1c3c4e08590493832f42d7a16ed053182d14691617b10ab8824443b32179d0609854b410da346305c54d22e156209711870894b412e9308b855882a8c184e0a27040385e9c3f8e16a706338789c3ef22a0b0ab88b6cc2dc2097118708249c3a8a0975065e85af4795a16ec9505c200419623a7318798324c2ca60cd305c587b843dd20ae912f9878043d26099305e98232c17623b110bf8829b449e6373492f9c32c445e60bb10be982e4c15963b110536875342cce283d1e618749a45e717f10fa88dcd43e6224f38b1287534644216669879c2004196208930ae98780417623e430bf8820443dd209111a6982ba43b0a15989cb9c30041546162106108a53413320b451a9682ba274e7080106588dacc192608930ae9878cc3c020bb10b6085fc410221f5112d287bb412221d850bc285bb43b3216a905934b6ce1562157104b887514529a20110b408aacc192636b38b998282c75673e1d041a4aace1126174b1d888fccc3a9a0a6d0fc58264c2da608b3194e87cc27e671667141e8749c120a1d491f514acce18023b0918e9854942e263601053e875f419f60afb0b7d87bec3f960c2b0b15878ac14b60bdb0a9d85eec3d56091b05158576c19761feb04aa8a5347c22201104a082ac45fda0cbd167685bb412ea1f9d1870876642f62091098e9cf5741846275d141e8a28c694638a3041282b14138a0a270ed38b54a69a70cb10ae98ea7460e928d3865882e2c2d96086d0f96822b4176217d305c982b2c13463d5385418758a5aa708010b9387a9c184e08070bd38229c3f8e16a706338789c3a4e08590493832f42d7a376314498c14c14023e429429c29342b4d30538ea48200419622e9306498224c2ba616730f0082ec43b2208ad043685e2c3f16169304c982dcc2da63a629749c32c42ca61d7305c587b8410da1d910f96822b43bb20bb105418cb82512708010ab88264419c238e30b768bc043e3a1fbd0bca8752474261e01044987a4c192609930eb982e2c11961dd9043682a0c55413a1393718324c19e60b0b0f458592c14ea2fe30ad3829343a5a0c150b6887c325fc7150d04e18c78c164e09290568874c43d7216d30fa18264c3e5a1f8b04364c78e3df216a904518d50445860b7a9371c200419a617330eb9874c43bb217c10af6831a249c71fcb05bd4e38e18021f3b166187f2c128209ab0aa84dd8e3a920cb11f518898c3b221f650b2085e4c3f260853064985a4c3b2615d30b3982b4c3ee60bb11d31c74c42db208d10aac4898e10020cb117d18d18e192608930ae98780417622063840887d4460e92fa3850582e2c2d960cb10436820d43e5a08ad0ff682ec43ac632e09cd1c5bfc16fe0cff0fbf4868e12521e009f51c26442ee20c3305198264c3b2617730f05877643fda08349a51c7a9c3b6a16a69c51cfc8c2d4d28a3960e8765c16f209769f91c5c9c3d4e0c2705138201c2f4e08a70ed387f1c18ce1e270e938c3f44806) (ReplayFast.packedGroup 6 0x88c9a77c299c18020ab105518b1bc14f6167b0f3d87f2c1856162b0be582eac2a361d5b067d82fec3e3608db0efd8796c6c0237fb05318209c150209711e3b85d14578e09091b3b4b1be18020ab1177d82bf43d4a3601067d85bec3df61fcb0b15878ac1036171b052d87d6c14560cbb0bad82b542a6a22af0f8883244410e16390ae485fd4555f16ed0ace82552455f2bc71c6b4f2be15620aa31b97877342a2e0baf0b2f8ebec3e260ca518fb4dcbe579e2c2f054b894ba565f081b060d88cbe3f960c2b067d859ec788d252f951787f2c3eb60a7b059a8bbec6c021efb056a878ac2eb52a2f8ead833ec6c023c2f856a8aeb2585f0c011ea78973c194a2efb053d859ec3f960c2b0be58306c60760a8095e7c300418ca0a6f1a438aeb46f1a1f5a92e7c3004659e1e1904e482a042f960a2b0fe5858ac3eb60b5b126b4cb3e18020aa3040d8306c14361fcb0615858ac2f960cfb0b3d8226c15022efb04a8827246c0208030a9c4f53e18020c811f278893c789e35c71b0089c8478ed3e4f85518200c18060a030b0187e8c709e224f86528f13e5df63d5115d64d13e3f961d5b056a4e13e7d1e2efb0a9287a94531e1fcb0ef58883c2c72238f10c785862471f0c1b0b0d830ac2a56165b056d8f83a531f171b1887858e2431f3c8f0b744fa3e2cf61e7b0615858ac3e3608db0f2d8f83c2c713c8f8600856b415fa0a991107858e43ca2360f13fb8c43c3f96166b0ead82cec45ae24d70b568236c19120c2b05108596c3aa9310f852d87d6c7c1f3c770ffa822d26c1f0ab11407825c478ee298d05d54883e2e36089b0fe5858ac3ab60cdb126b4a03e15621e510ffa825c4116a226d05d549fde2e9a1e150be88f1dc3b1a2955052d4b7de2d2208b09afbce0b43f7125f78f698764c19662a9c98fbc2e9c48ee1ea504928bbec66360a7b0b3d879ec3f960c2b0b1582eac2a361d5b067d82fec3e3608db0efd8796c134e0c01055882a8c11ca24d70af087784150209711e3b824243a4e37fb05318d9de784e1ff50bfa8ab6c2c7217bd180e4f1de18023dd10f108255248ef0c0115ab8563c11ca2e37177d8cc6c14f6167b0f3d825ec3f960c2b0b15878ac17561deb04ed87cec19f615ab0bb58306c2fb61eeb0f2d85e6c134a3e37185b857846e6e0a8104ba85d344b1930b7855189bec4b0e082d05314dcde15620aa30af0877842aa209710ba28751414c616e90416828643c1a1f830fe44f8de7c222250971bc3004156215ad0a928744c6c020cfb057d85bec3df609fb0fe5830ac2c561e2b0a958206c14b61f5b053d879ac2e760a2b065d85d6c10d60afd1c6b85d3449ae15e10ef082a0412e222d70eaa8288418423086916bc30042b5a17210e908c21a49af0ad5059a4e35e18023dd104aa878842b3a0a810b76857843b921e1895abc3004702e09a704728f15c6c020cfb057d87f2c18560a5b053d8316c7ba20955057e878842b3a20ed058a4f15e18020aa3177d8cc6c14f6167b0f3d87f2c1856162b067d877ec3cb637fb1ee88255414c61e2112c38965e2bc20a809ccbc7b441926322898cbc30042b5a15250b898d80419f60afb0b7d87bec3f960c2b0b15878ac1356081b0b8d8296c3eb6153b053d855ec15360a2b0e8d832ec3fd6175b057e82b545ece15e10ef082a043aa21e2d0a9a833942dda0a430ace826743b3a16390baa82d64144208789c0bc56b4578e2a670a9285c4c6c020cfb057d85bec3df609fb0fe5830ac2c561e2b0a95826ac1036171b0fad828ec2a760a7b0abd82a6c14561d1b065d87fac2eb6086b0b6682bf415aa2b670f16877845ecf16190f0c85ba42b923b0095b3c3004156215350b9a8339415ca1de10b768290c150209710ea8826743b3a16390be88a76a54cf0c010558856b45df6331b053d859ec3cf6097b0fe5830ac2c561e2b059582eac2a361d5b04ed87f6c3e760cfb0ad5829ac18361f1b046d874ec3bf61e5b0f1d85e6c3cea16cd04d28f89c3b2a0a55067282b942dda0a8118938f49c464e097104448da342e12178d0bce82282464f1de105f84f49e15461d510ef0878644b0e08391b1a4c49e5f8e1d5116134f89e180226271fc6875524c4f0c011e138bf1c584e222784a087542784f0ad50a9a4b09e15620aa30ad68bf1c12e21e2d04a285d8c7d992fc78551877842c5a258705314af1e15620aa304728d71c488e2efa9ae3c3004156215251b00833ec15f616fb0f7d827ec3f960c2b0b15878ac2a56171b0fad829ec15360a2b0e8d832ec2eb6086b057e82b542a6a0b35061685fd43fea15e104b8854e42c720a810ae482d642dda0bd10f548267410f1264784a882a02748f1fcb0b15833ec3cf63c479b008bbea588f15c9062185c72488f0a7b0b3d825ec3f960c2b0f1582eac19f61dfb0bcd8dfec134a0a630ba28961c3bc2097092c3cf6b44d0e0c2b05f58306c72b53e8784c98552c124536878ed0878024d0f0aa30ecd859ec134a1fe3067e4f21e51420cb29643c2534154d3487860087e9418ca0b349443c836c787530878b5683222410f0c01055887c4419221e71054b8239c6c020c39067d87f2c2e35350785d38d8024a0f3b2105314e41e18020ab10551822143e923007061582fac18361e19050c82d84140a16e90fde87ca419fa27910eb44c01e2dd6167b0eb48767419f937fb84168c6224ff717cb051587f2c2c56081b190d85fac7df535fb857585bac3f960c2b0ef58306c7df716e9050c4bbee3d7a087504fe49bee10ea3afb847287af4671932fb8bfe859d245f71f4d163c4f3ee156209710f088ddea49f70c010ea08a3ee14c237e10540483ee100220db136d87cc26ef70ab10be582eac3c361f3b04b88cc442dda1d450fde8766272f71d830b8e4a5ee52760a13048985b143b8a08250b138209c194e1fa7053385e9c18ce16671d88896d42e960acb064982e4c19a617330bf985f4c1162229b18e585a443a4e09a70f76822142f0615f91e5d85bb43e761fcb0b8d854e414921f490b348789a79771fbd0eae8bcec19fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7105038759c192e1fb10f4b8ec444b6a0ccd0ba582b2c19260b93066985f4c97c215f904b388a6c11cd4be18551856b4ed821efd04fe8d7d416f6177b0fe5830ac3e760cfb0bed874ec7122200d050687d8c125951e1863396b82c3c324113b6087bf46bea0b7b047d87f2c3c56085b0f9d8256cfa415ae19d888f3544b6a174b0fa58232c15960c930b498264c17260cd304c585c2c2fa60a75060393d82d1c30b7b047d87f2c3c56085b0f9d8256c2eaa2949269053d86100e4560bbb0c2a8c3dfa09fd0ade824f43e324f41044385c1c10fa16bd065e8b4ac14c55d61853d879ec3f96162b0f9d8796cb0c14561ad309d9842ccd59618400832c445361f3104588593c15f20acf05688234452b61e00bb30c77e42bf235ed2330c309cf4c3229b0e9356986e64217f105d3991843e761fcb053d82dec3dfa2c05066687c9c6be95461845485da2c8c368611602511862d021650bc30c33443e6158619d4883002d0c30ccd3fd087bf4e7422fc1127185f2aff431e7b3b60858ac3ef608a31d148e4841286094f0517857449743172d04465ce8615620aa30f7e827f45f820b7b0bbd87dec11f61fcb0615858ac3c560bab0a8d8326c1336085b04ed87f6c1676087b067d856ac2ed61f1b0bed87eec2ad60b9b04ad9f484f2423e111308880344602348104b89e2842b461fe304de824746fe978a1860082a8c2b5a0a6304d6831f43ec61f3d04ce876742b3a2a6b054085f241442389b05c68756412ea1fb926e05cc8619620bb10ab882e9cea417d218baa8ad845b224d218ace82c52ea4375c10b33833343e4e6920bc90c2394117a2aaeb490c2ac4154676c10f7e827f46bea0b7b0bbd87dec11f61fcb0615858ac3c560bab0a8d8266c13b61fdb0f9d821ec19f615ab0bb587c6c2fb60b9b04ad825c44602348110068298c18fa3599047187d8c133a1d9d0ace8da3412aa17550f7289d742f9273c104d28cf6c121243c0b9e0c2ac4128a088921e0c2d64171a0a3904ba9370678ea0a0cbae0c2a8c10c649c0b2e0c3004159216c91688567062dc21db51d59527062cce0ccd3b6087bf42f7a35f505bd87f2c3e7634e8bb60cfd0441923c61101d51b06145221ecbd60c7b0c11460b7b0bbd87dec3f960c2b0b15823ac19361fdb0f9d82fec3f761e7b3ca08e24413fa342904de52306199a3234b860c33ec2df61fcb0b15829ec1976394104fe53d0610020cb10f30855843bd14741a4a08232af68308eb0fed82fecf2814b418400832c412960b4b064982e4c112615d304e982ec411621f3122a0c7a4479217941855687f4452096941843e87a629283099338a0c22cca28309490b345850618020ab106488239c19ce0af91afb9590616d6171b0be4854e2f4830cb105c58212c19260b930ae9877cc8483218905d85f10619620c0905228af543f597441855e8338aa8831e950410878028883360138205e1062e060922ac20c7f941329684184fd8e242908317b505365c10656023890a820c77ac3c3620aca020c5f2c12561fcb0a95829ec2d762b0104fe59e0613461ee30fd65ee0612463c870b345ae062e660cb306498764c112615d30f698c72abb033e870fc55b6062e06092304a582d2c19260b9304498574ce3016981a8c0832c29303159104585c60613a631caa8c0c574c4782174b05e58578c13456e818558856b42a6a0b350af8878b28d0309d70bb388d42b50308cb0f008264c3d25728186228268aa5030927042c8789a85031d5b0bad87f2c3c560a7b0f7d8f552a903154505315920673da2c9b05fb5e206180215ad0f10878542d9a1f54a840c30042cb20885238085e24109216b70edb831dc565e0a18a380c817c7cbe0ba706008effc8402086506328579c14de170115e79f0043bc2331f3d0087f2c19f63601177d859ec3cf60c2b0b15856ac11b61d3b0f958796c6fbe1d55063087544513d7a018ad687d6c2a760a7b0a9a8bbec2e261e2ca100c209cd8017c018b8d88cbc3e356c01b8008bbec3e260ca50f528299c702e3196ac00c2a8c100616030b1c5c00618020a7b0b3d87f2c185617cb060d8976c15013bff8600822041902090113df829e4114a0ca50b12857e45df63289053d859ec3cf61fcb0615858ac1756166b0ead87cec11b61d3b04dd8796c7efe1de1126b4fdfe15620aa30ad6825c415aa15351ebf8768c3c593d7f86008cf7c3aaa3b0906508288418420c890a968599c12261fad05c587e2c1926099304498574c2da60a27045385c9c100e1fc70ed38befe134e37bf98e58309a4f7f22bf177d87c4c3d4a0a671b00833ec2df61efb0fe5858ac3c560a5b0fad854ec3d760cbb0bad8cf7c702e0954915fc2ac415460a7b0b3d879ec12f61fcb0615858ac3c560bab0a8d8326c3ab61f3b067d856ac3e3608db0e9d826ec3cb61e3b0bcd8b0fc100616030ed1858e4447e1de10f78822d2447f15ad0f168f09a587f0c011b008fb7c67be1d55051082b54166a1de11b6f4df7e154615ad059a8877c2a6933df8551856b4122a16ed056a85724166a15350b8e8877e3bc2335e9f6fc2694624e3c269b6fc3004154615ad04928754461be1e210f9082b543eaa153519af88d7a61bf0c010eaa825542c42235f1e1382a8c2b5a335f8bb1878b246bf15ad0a9c858e42b920b590b76821e45e7608230b664f97e154615ad0b1e878f418c60ba3138d859ec18560c1b046d874ec2c3215350ef0878b240bf15750fd383004795e15e10ef082e9c623e08650632829bc1902331f10cf8296c748e1e5a90cfc755412aa309f0fe5833ec6c022efb0b3d879ec1856162b0f8d8236c3e562f1e944fc7d242a71309f8b9585c6c3eb62f1f8630854d43e9217f50ffa854e2663f0ca504fc8bbec3cf6162b0f958796c18c21d54988fcd3bc114a0ca50b128bbec14f6167b0f3d87f2c1856162b0be582eac2cd61f3b0add833ec13761dfb0f2d8dfec588e0a6705518298c2dda0827060082ac415020971060082a8c2f7a09150eaa8288418421621064482f8c10b922ef858587a2c14ea) (ReplayFast.packedGroup 6 0x15d30f198282417615cc98ae99b32619260b8b0fd65d32619620b8b0b6587eb43ac658c9859685cb455c148c98f898599ae19308b10b48854e2c1930a851bfd503263c0a0c24bfa4c334c2e660a6926c4859a2ee930b130a898298ace930a490f0c51d2619620c090fd656d26af125140b5a4c754c19a63eecb9a4c2a8c117a0abd1a3650d263d860c12bea4c32c4e28251412b248264c2e661f33159a82ecc192616930f3182fa42ce60b730eb88866afc93152718ea82c9adc93152705c282c9aec930b050bb8559261962714123a08264c13460bd30af983114848152498be5824ac3f96152b053d85aec2dda08dd045e827f2c89308010aae97624af1216690534820741692092304a58752c19261d9304498202ca88157898b99822cc19660c9304c98764c2e961f8b0ea598e2612461e23048199e02bb130c1d0ff69ee029b137cf104005d6263f8e08012744856943b4a1daf0bd7831bce31316950bf987fcc83130c9304c985d2cdd131f8b154653a26144e0c672f0455a2695120cb0b344c7d3483e14689a4208c284f2115a898b4982b4c3e614a898ae987a2c99120bb0b144c2644d91142898b1587deaf91317e50e9685c32d9135a3104585322619a24ba0ba44cbc8415a554898ac885bd2c9130ca326e88228af1131f793d849c2244dd64708b844cec442e960c933384502262aca1594bf84c9b8467b55f098651828342ef60c2b0bed55c2618b21526b384c2574e9e147098ba58aa32f613080105c587e2c192609930449822cc3fe6095d0aca9a4242cd20c410f00554269c12095d25049c7c2f2131665067a564262c9232fcb484c200411661ff3053482084132941098fa687be483e15e098bd3940243d4d4e0984ae92824551a62090ba582594192617f30aca528263f1609930ff98fceac4130801154685d2c11960c9304c985ccc2fe61e930f00820042b2a099504108307410d15009bef89c7c4d7e22a8d040085d2c11960c9304c985fcc3d261e0104ae96102d7e32a8d0ba58324c2fe6095d21f8c75942b297df1840082e2c3f160c9304c98224c3fe6095d0aca826543fca49f18eb287802e3e30cb104e685eb2c3e3177105d8507c6ed824d310f7e9fdc471214ef184669abc419f670c10fe58270c75c15af194568296ad5e308cd26988dc8472aa7040b178c24ac5c027470be78c7cc4116217c10fc087802e9e317330bf9859a4183a1594bc78c334c2fe6383ab478c2e2cbee21f8ab878d34c4ed821efd11809fdc6731a35f4afb8c324c132608930b69935c2aee309490b34827b42bd17b718b1487802b6e3166704668319cc2e1737186588224c3d260c9304c98334c17a64a70a6b8c200411621f3105c88f2428ae30a7b0f3d87f2c2c561f3b0f75945c67c226fb0b0b8c32c44b6a3b110ba582b2c19260b93066985f4c5f7e0b3704cb87cdc94e308b10f98833442b220bb0a138c2a8c2b061523053185ef410b974718be5828ac3f96162b053d85bec71216871aac88f5843f960cfb1c48879ec2c561eeb37d8cf984cb821f68bbd8c300419ca1ec938e887552f7633355060056ec63b6a1d2d0bd652ec610020cb13d98916c4ed620b110f588745c112e3b110ba58916c3ccd45b18658856c43e8e1ec70f2382f1c762215f90ba58581c150e0c930bc88e16aed630cb12d5885fe4106e7151045756ac6e5620a770efc998c2e5631e6d2958d92c42bf2096d2b185f2c618020a7b0f3d87f2c2c5617cb3f98592c615be16d712da8ec442e960acb064982e4c19a617d32cb05fcc63e761e5b0faa85d5419ca0ae50b768245415017b318b339c0c4b8620c072a9887444140e1d670b7382c5c192e7130a698d074415457531855e88902aa633e110b93998c4100e1fc7063385e9ce26325b51d8885d2c15960c9305c98334c2fa62fbebb18cc72c134d563192da9a8c2cc631eb70fdb8f3546bd95a31938182762d4633b110ba582b2c19260b93066985f4c8cc15c318be5824ac80821fcb0a95829ec16f616bb0f7e8328caba208a2b818d474417f215870573830dc125e1f2f06178ec444b6a174b05658324c17260cd30be98c72c18ad53d186518228cd1a21e5b0b15879ec9ba31efd04fe95746133a34cab2e8c78042d020a80bce8c30047cc21f6905649c7463e420a80a8e8c2a8c95a241d18f9d832ec3f96162b053d82dec2df61efd04fe8328c11460b63112052b4681a21fcb067d953443ef608fb0b15878ac3cf6095b173055346194608a31ae09a344616a1efcb468c7d54aea21754b868c2a8c1946475104515034614b60b7b0faa85d54194608a32ba8c7474173a16eca3a8c2e0c2b062420ada8c2a8c3d8615c313105cd462c9231d50674827b465f97d518aba9e544caa16d5193ae98e443f961f3b22a8595463ffe0866a2a8cd744b0c17951845392542b2a3275d0efc9878292a3172726285c5463bf215770f7c857e410ae1e4f06479094494a20ad30f6985a4c3b260b7306598ad7294a30801045887cc43b22345aa128c224c192617330eb98ad7298a317a73fc85d14610020a690b34824a42a921e00ac28c56cc3b660c930b498224c2ba60ad3114d5fe4610020cb125c882c442e2208971d8885d2c19260cd30b988799a97236c1106509a6442ccd6391860082bac14b617690faa85d543e423290aac8c5f2c12561fcb0a9585aec7ac16991866682e9c10020cb129488598412c2156105038561c3d8e42111d8885d2c3e960c930b49856cc18e67760a948c2ac41546431105c387b9c186e1f2f053885e8c4b6a42113448877e491216891a848922463aee2785062b542463dfa09fd278887f2c2f961f3b39d053c4618020aeb052d85eec3ed217691ee885d542a3a1d9d0f908c40413794311860091444ed821efd1afa9a3843e02088130f0514463df21df90afc9c8443ada1dfd05fe87ff419ae1df706278233c4f0a089305498324c2d261d73057987b64175216b8b908c96d42ada5c1106135084614f633ad2eb0570464f0a1e26b608c3004156251e10f8882a442ce2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de51c10820343ca2097504b882e341112090912c052be63e4e70f126989db0413fa1efd1afa82dec2ef608fb0fe5830ac3c560cfb0bb5827ac3c4e6fb13cdc543e65f8216ed047d876743c5609eb0bb453de62a9a17b53a548209412ba4a09053656de612e61773129a52de67cd60c00b9bcc5d64174e4178b1bcc5f2c12561fcb0a95829ec16f616bb1614555e62f96092b0fe5854ac16f616bb1c90525e63f96162b0f9d87dec72414179aa4c89784104e5eb93a3c876a43af21727040387f1c2f4e1da7063382a9ca5023b0913359a0e2f8f3154d3ac49b1e6176a17b50b775d1e618ce1727040387f1c3c4e17a70ed38229c144e0aa70493879649a6241f13b60827f43dfa16a71afa85ed416f6177b047d87f2c18561e2b067d85dac13d634810a9385e64f3720ca11d84966e4184d79b9b4dc8dd32b3730b7924dc5a6e67ec226b4a4dcc5534d3b251b985368836c83730b8b3e9487e2abd730c270f4482de482720c67040392ae43c4e0c070f2c9b54295731da90b9385e9ca5026cb90fe38769cd0716cb9852682ac415461da706038249c2b4e2021239c934c4dd521efd1c9085ec416f669210fe58568c10fa0cfb3d609f9228e730c010f1282c9418b2570918ea82c9c3b8608a305bd823ec3f961e2b047587cec50b608ab04ad89e242c422c5b0630858543dca0954a09cc3284a3a20b990f2c95c2496321727040387f1c3c4e17a70ed38319c114e0a270f029a0e44f0a25b51b2482934170a1f3b0ad382c9c3f961dc31d705a0e6196279d9065099764184e51d12b8492c64114e0a270f02859244f0a25b5044987a4c2b260b8504228324c13261d930eb982f4c2ae60bb10aac826442db165d9855382e84184d79d9bb6c961a4154d69d98b6287714762225b50ba582b2c19260b93066993b662fa6229abb6cc309c144e08013c6c95c24963208a70f02859246f3658510fd4859a42c5215ed2bb88546447aa25b5226cc76443c0178d9a6989db0413fa1efd1afa82dec3f960cfb1a408549c15620aa306038249ce74231d50bd882c9cd24215a33d605cd662b6a2a8ca9acc200419620aa30fff99ea4e8d21715304c82ec42ba61dd305e98324c2d260993066985ccc171608d30f4987cc4fe9254690ba898c64d6920a010b4087e043ba240190fd48543418521eed04f6857b4bb3257990f8b821bc2abe084f0fa7923042f060ca305bd87f2c3e7616ed0ae19fc243f5a154513409bb22af330aa321cc9f664187a0a3d0fc7823f42f061e7b21448328a873315b505365f666c9324598aeccc2ac415461dcd0be682e3c2f065f08a2ccd5264d33216053a645a66615467c9926989db042dda1efd04fe85ef46bea099d05bd85dec3f960c2b04ed833ec2fb6200d0531985043ec6097505065f2663c4a08270e9382c9c2f0645c8aa4cc5964e1e16499860087e9410ca168f04aa85e0c12b6304906515826610020845398c876446f3673290682833644aa21fa90b1487804d9920892a58cc5964124d7319b18c9d464caa16319855882a8c3ff20c05054785e0c4091751986589246419260cd305c587cc410121faca48cc2004196208930559821cc1816150b0b2585d2c179642690b40821043f020b8134b485d4410121ff1066892fa4803254190ade99ba4e83308750b53550663e32776904748309479aa09f30b34827b42d261db305f450066154608030b0185db4149e6b6906519eea4110a177b0be4830ac2ed54be9af748309479aa09f30ef9859a42d260b930ed98212c13da0be90636823a42b6a1f190ade90da4f9d21e0f052782214d6d15ee98b029ada4eed215bd237499ba686d27ce8a374c56d418da1ea70bc58e2542d2609a30b058558c10697ce985d3830048ad21e2506538301c104e1d270ad382c9c646a25e11ce68770c150208fb3f84878543c56162116e85dda611321f190f14823a41186170534c05ada6154608030527960045f120ca2a1b4c2a8c187a0b9f0ba7823f43b861e7b21448228a8ad31efd1010856bced8169698f9882b4c2da61ed30b498264c3b26160b0e8587e2c1966166904f6929a4551a1db5066a87f5294d31fff0fd6829b4115a1fb4a134c20042ca21e0105a987d44b5117469b43482a9aa8d308010ec8878042c523aecac34ceb6ceb1168699d6d9e22290d31e0520348f3542bda5140a034cc7542c921e050aac830943db23b0304f959ea614520b8525d45eea62f060ca317c4878e29753080122d48324c3aa60cd30b9987bcc11621fa90612833643f021650a2d4c32c42ba61673067982ec411a2250504ac8de6c92521f590fd45baa69a6220c939d05daa610021e910f00858a463d97aa98f828ce4413aa1770a554c552ca55172a9984d94aa63cba0922b154c28ac5c56331abe54c30043f4a08650eaa532a614ea0c8cba54c5ed4aa1154a98b8285cf43ac544a98f508da1af15308930f498324c13260b8b04a58232cc71140a98f2e9c502fe531e892f94c7974b6916f29860082ee42f720b2104d459ca62a820a80a394c25c416420c88ad94c20043d2617490f005cca6184a25b50f79857ccfa530c9304c98574c2da6229aba94c55042f915529855882894128a0ce30b16825c2d2530abd3064524a6170a6628b894c2d2c82520b9304e9504a6f0c24b40bf14d10a4d0e15e298f898277416454e298660820a2ec531f5b3c148236acc530c2512da857cc4fe24a50b514c75a476120a790efc827e4184e16670e938fa6c12264828ba14c30042a420c2105b4510a62eba6fc8bc14c7f2c1856167b3814520a62cba63c8b814c7cec19f636010b7e827f43d3a6fc9856e85bb29f93173306598324c3b26174b0ea58248c3c460b4339e4c240c134553c9bba482a8ac7931f03049150f2615c609a2bee4c98d43f595dc98f54821e2db930801376494724134608512d405172618521eed2b2087f2c3e7635c919ed54726100276c9059682384b50209a2b764d632419614ec9b164832c2ed930cb1059685cb41346174b05658324c17261fd30be9987c2c593) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfb04f5875a42a820a810f108288410ba33db0fdc85ef4144a092504a2875642fb20a633632825c43e920a2d1ad8530d618020aa305b582bac2db60a7b05bd857ec3ad20b230aa08570c3d8616ed0531822ec19760abb0b5d830ac2c561e2b0a958246c15360c7b0fd585fac1636092b054082884f1aa1f49349482ba493aa15ad063a831f43df949d58f228e9aae3ab0c01055185e0c13061d83053187b0c2a8a285b0fe585cac15d617690eb489d742a820a6106008788414420879054d85a6c18561e2b045d82eec401a3380bc6ac2ac43ab208290edc85af43d0a094512668338afeab0c01055187da415d616eb04f587f2c18561e2b0be5826ec11f60a810591857943d8630810b8e5755610020c01055193a54194215a10b508780411260a930f498564c1926169304c98764c17160c4b04c58232c3e163b1139ac829d4ab226685053685ed4176a08950f8a83254cb2a167b0f3d830ac2c56176b046d87bac3ef617690fb488944df6245950524976542dda08290bce8330416825e290f018260c2fea161d0531824f415c608b504d1874f4101d5d958ec182c8c12860c8d0f6882d3acb2b38910b775165618020ca904549eec42dda0a810fb4857942dd60c2b04dd944542ddd4e95ad8a8eb6cd9295695860082bac2dd609eb0fe5830ac3c5617cb0f8d823ec15020b2304a88ffb2d92b77150f5353256100220db11b587cc4116255150b688574c3c020c93042082e2c2d2a1d0d063657c562f0616c9278acd724164577158e9685f9418da1f8b04c98e042b62b16c50ee287f14104a3b1112da85d2c15960c9305c98334cea2b17d32a8ac7cc4afca08b0a28acec442e960c9305c596ec2922b0b290f2287a62a22b08bd1cbd5845612f21ed10f985f85649ea0ca304518270c2d865a1511288dc8476420aeaad0ac2a8c3e7608bb065d87f2c1856162b0575829ec18f616fb15008298c16c63e48a20ac3384669978158a9e8320c3ac56815842696ec2902b151906745c056553a081d2554580562dc27648a00ac20043cba4fc90b34829a43f0221a2abf2c20041962786122a082ec2b7cb08011e6a896d4ebca0c930669875cc8dca1d910f00824a475d975e58400833cc2e963b1139948309413e615f30b498264c16e616d32372876442c621e01049487ea411b20ab8a372c20043a620ad10f00855243f521f390b6c58b962ba60bd306498264c2e661d7304b988372a9cb1d3116cd8d16a89cb0cb105c2828a463aa52650534824141a0a173306498574c15660873067985d2c176208e904d1823442e3216e30f5c5cd9658f23920a9b2c5ef4c6cb0b2305c185bb2facb2e6b04b7575962c921e050b4187762eacb15ad1156831d2cacb09510a9c51596154615ad05429b69414c6167d0bde85bb418ea16c91f6a57996194608a305c189502eccb0c010aa0879043c314665840d8306c3f960c2b067d85dec6e4152659e6a896d4e8a142658ee19bca2f8cb1d41054057196d2820a62b632c20b413067440ba32c2ac42e8a1545120e5119615620aa32fd282894168a1d450531825c4130616bd140457e9615620aa304d285a143d0a67a584b88c50c14c57ba5855185e0cc74a09a536d282a14659963a58558828946c397da596e68254412196da5855882a8c134a0c8505428966a8b4b0aa3067e822f4157a16ed05318270c168a0c1316ad882d4155a0910a752cdfd412e176a58be5828ac4bc21fcb0b158227c16f616fb1b905ca96180217690fb487ca42e523f10ae52c3004f14a0cfd1cb987af4713a30eb05405e2961546167d043e884ec14c621ad04168c6b2814b1d2d0bf2831b4450216b4a792c3284100e57258400964942e4e17a70ed38319c114e0a2705538309c2a9a16a10ad08780411261e9306498264c171608cb39ac5649610ea17270bd38769c18ce08a7051387c9c3d4e25e130628789c184e79c50b3e9df1449ea16bd06518228c706a178304a187cec58f21d270fe58569c16f20aeb1dda85da4540208a906148549c164e0b850f689cb143d723b11111482bcaef8b0c012d6287f2c3e7635d11c1a85dec11f60c2b0f1585f6c3f7609eb0fb48b3842a3a0a8104de87d043dca3820bce2c3004758235d110648e0d419fa177b047d943e418561e2b0b728760c137609eb0b8e8b3845e215ac585bd9481413060ca2b962c93d42d7a08a31c1a8250c3e762c790fe58569c15d63bb5052685da411520a6d061482c9c732e0b8ab062c76a4818b0aa3061387de44f0a0893054987a4c1926169304c9856cc17160af30f2587acc119673591d88829343c6215a735028b1e46ba22b491c9082dec2ef61f7b0fe5830ac2c560b2b0ed5877ac2a36099b0fed82cec2b76087b067d82fec2ed60c1b0f8d85f6c3a7609bb0fdd877ec17367b85056294a043f3217a90a9399e142cfa16bd065e8298c2dda0ae30f8e858546a8216a90fa187ae4164d6785867e87ef469d17b85855195a1412320ce92ec2833f410fa438585319f6162cc6332caec2c2a8c127a167d3cc285af414c60b4510685e616124e59090e9385e0cbd0a09510f728db7470424204af42c9d6c7eb60a250f228e072ad0b29590a9359a16c6f272050b938201c3f8e17a706338229c144e0ba70f93907c42d4e0c270f449e214194251d132ec5e2169ef20aa7284294742910b0c010f208f16aa10b4b050558829c43b9e5b050fe587cece742097b0f15875ac2f362610ad82c25ac2b362610a582dc3c49a6241f13b608d74413fa1efd1afa82dec2ef61fcb0615833ec2fb61d3b0fdd88034e80a0c01055882a8c2b5a6ea90bd89a4842b4609bd04968247468522a6b1ac65a81614f649790f3d5c816174e7c04a902c2bac2f7637b4a102c547413797c05a57c8789c7c221f273a02c300415620aa32698907c4ed8209fd0f7e8d7d416f6177b0fbd87f2c1856162b05d5859ac2a360c9b04ed87f6c10f60cfb0ad587c6c3f3617db0e9d826ec17361edb10068d204e6f21d2725bc82a043c42328d06108288414c60c7d0fb18d664133a) (ReplayFast.packedGroup 6 0x5c9d84008564416620a6d05c585e2c3f160c930b498264c112608330bb8823843c021fc11c0857c7619f60afb0b7d87f2c1856162b04d582bac2e360b7b054d828ac197625112d0e994742dda0b830b64978a47fda1d68b28ec32a45d6a0bd9351456476e23a691d84d38289c6855711d8fe285a9c134e16652420928244b42169528f682e2aac3b0cb10ae98d60460e97a1d8fbc8789ab43b222706005a876ea520c00a50ec2a8c3e760cbb0fe5858ac14f616fb1640827f2983b15832a405d07619620ab10642825c42fe20bb10ae985f4c19260b932ff65807615461de329b25ffb6d4ea08b0aff6c2e2c15962a8ca7f6d2fb4930177ed8ae985f4c19260b9305c582b2c76220c6ca5f6c32c419a60ad3064985a4c2ba60b0b064582ec42cea5488aaf6c2ac43e120d090bc65e7b62f1e0bd71a158563a93db427104e1978a2a3db0c930585827b42bda241b234485f9465f576ed85758fa443dd566ed8aba8301c9f9a6fcd0ed4877e42f4e0a27065399cb4f2da1fc505bc825e43a4e0b270bc1945d411520ca905949adb4cd9a1ea73b8a8569c3e9a22fb3b528e8a4f76216ed0bbd822f413ca0c2b1fe05adb6110a1f492b4a87da4beea09510a9c85c6c11361fcb0b15877ac143616e924425e5b6d8da716d0ad396c54dee9716d8a8687d3445f676a51c9082dec2ef61fcb06158546c3e3646f522168ec44d3b2174b0e938324c2f06088506698b7dcfe596c6daed696c54d3b279cd0ad38749ccd121f4d101088bec56925e653b5282dec2ef61f7b047d87f2c1856162b0f158546c3fb60cfb05fd87c6c13761dfb05cd87b6c13d642acaed6c836cdeea46cd0ad399a243e9a2021117d8ad24ed4a392105bd85dec3ef608fb0fe5830ac2c561e2b0a8d87f6c19f60bfb0f8d826ec3bf60b9b0f6d827acff9a42ad860082ac41546178337d89a4a414c616c33b969fcb412a21e510540825c43c420a21055682e32fe5b15390b1c99704d8ea0b58bb96c5c94144a4564b396c30041562082505e28836cdeea15a70fa68808445f62b4933429da9472420b7b0bbd87dec11f61fcb0615858ac3c5616ab0ef58786c2a361d5b067d82fec15561f1b0f4d8236c3bf60b9b0f6d827ac885a0ae923668249c2f321527395291694b94a75650f20827c417c1442d853687e2c837209930e9385b4c2f0608850fa49c322ff9b1d2720dc829b2df9b75890f1353f3618ba09dd0f138289c3ef26bcd0bd39e222d79b1f9929408a5ec2a4d53cd855187f6c19f62acd0531577362fb6160cb6e6c5dec6f121538bae6c268c4b6a174b06499e3c2f39b1e2704ee877e4144e15ad0bd396c54d3b215a70e9387d3445f65e651e3599a12cd9b0c672366c2004811a0a7905e287b14c19a0bf90ac382b9c186e1ecf0b17824bc3b9e17cf062b85fdc2f6a46f52866923362b4216a10f0054336ff1a082eb066c3004c29a15890bc487e24120e1567051b878dc156e15b7049b8565c2bae153705bc825e43ef27d0d0bda85f5c13ae46f50bc182774ff1a1d693746827ac6aaa1e2b047d978a2c29b448d324682a9c1962564d0f58826c4a9e9564d861382de412f21f793a268281c3ace16e704f38245c162e1f670ff391bd4ff1a0c16ba26c201c3b4e0ca72fc68341c3b0e1787046387c1c188e46f50b239fe36e81a0800afc6c789c13ba08a70b9385a9c144e17a704938749c164e46f50bc19b1d411520ca926c68569cb91a6e8ca6c6c30043e9a1dc3117d85c8c646a25e132e085bb42ef67f550540830ac49f64b791fe05ba3614da0b8b0bc587e2c1926169304c98302c2c160cd5314682b84a7e9628d840087804102a3810ae46c2004ee2a0a6d060787cdca819648d9d6d9f592891b1fc705539b1e4a11a1d473afa82d5aa11b08070b93947d2811b0801065896c34162217110f3385f9c3bce17310bda8b0eab61b1da7040385a9c2e4e5d0d3e868b9aca3e97d0d8bda947d2ba1b0a272a865b43610b21fa8a686c5ccc831208b2aa86c309c1002710d0ad287694195e17b5108d5c436124e1ea70eda97fd4154d7e0d8ee185ee2bc1b16693706c207412454e0d8400829b41716178b0fc58324c2d2609930ae982d4c2c1616d3114d822c4167a2d9d05708cf92e81b0a6d2a06c5e2c3f164a090b498264c3b660b3d05f68e04417d21fe5057087802bfeb0a6d0bc587e2c2d2609930b0585b4c3cca0b3d1c08883ec15c20834a9fac7994167a0bd4a1facea0c2e617df58400878045b3a4df584e085cc2ebeb08010f0b832dc3b5e71f10eb782e2c2b4216a11c9a547d6184e08a704008289c2f4e0c670553856842d4266f58f0091bd611261e932d7ac324c13260b8b04658aa32a5eb0cf90b3358bd617161f8b06498264c2ba616d33d305d3d6f1ea154aaa7ac225c9ce964f584c28a02289eb08b33c7ac264c3f162c050536523d63c4615ed0b11543d63cbe71f10eb78b86c2bdd5f75947d83002deeb2c3b264a53dd618020ab1055182bac3dd61fcb0b1585aac3c360c9b0f9d82e6c3cf616ed0fde833f4922a1d990b5e8206414c609a50be18782410f209210488545d6fcea71d5345a9b9d2fceb32350fc69b9d63b4e6c74a73ac200419620b110b888745c3cce0b31353ac334c94eb41890b695c9d6199a275d12089474410ea77c53ce25b1d6100e08a7051387f1c2f4e0c6706139eed419f616fb191a923043f96162b0fa682a9c15d60b7b065d8569c3ad25f1524da5eed6e3aa5f3526da833344eba241128e88328cf38a24f5043a9df129b6b0aa70613906d42ed21d693d5a85b242b4e49b58e9396c5458760b79264a506d615d609eb0fe5878ac3e7608fb05918770cbaaa15a6bd5ac30043e9a22cd0ee18978416f608fb0fe5878ac2a360c9b04f5875a42a8216c905408756414421fb8b45ac7e34194608fb0f15827ac2ed2275d10b557cd6b66a17690575827ac3f961e2b0f9d823ec9e295b3593ae9ccd43f964c34b99ac300415620aa30be582eac2a360c9b0f9d856ec2dda15c32f1485dec11f60c2b0f1582aac14d6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83505c083142e34762f511e5906e411624e0d04fc8269c2d220927044287d24b1463e110fb482bac2dd61fcb06158546c19f648a30f8d8d8041872153905ac8310c3c8a0b2927ba5628e10025f2313fd5228e100217cb0f9d8f844df6235fb2f91c24f45b3a0b8111a65dc8e2cce1f130f6e8309cc5ea23cb04589348c2bf209a70b4887964ae120ccd20118789a9a4762f511e59545411621f310afc8269c2b4e16910ba88333448221783117d9799456920b7b0bbd87dec11f61fcb0615858ac3c56151b067d82fec3e360b9b04f5945c43c4e40230a939ee94c74a17253d01858e414920b590fd48770c18527f08a011ddaa4a6b17fc3a7e197f0e2e2a59fd061353f0ee8320aa6bbe1c7b742ccd57c38bf987fcc8f870c9304c987e2ceb856bc384ca87f94abf973c385b2857b419e963c384d18750c2e061622aee1c2d942d0609f4a6e1c2aa47cc175c385da91c22ab871d4304d15970e1a066ec8a2e1c32c42d62159127f6822c419a60c93058588e443fda7ac2af61c340c6bc21faca761c224c1926094b0f2e9e1028d8715913b245eb0e2b2208b13a4482bd295871667048985c9c184e17a70fe38319c124e1e27326189e14fe5164c38f2e9e2a289872ced045e8e5b2b1870c01054089ad4e85170c38af882432a18709670ea687a5a81871e070ea685f1abe870c0105589310c16c217610ec382d1c118e15c7068087c043c0e7c030f448293411ca44430aa38f74412aa161506509590c160e1f792d218aeb482861ebd042c87c1a8287668915d6857e43d7a1687232187c1aac871e590efc99a228c871da925219690e3e4a7e0306305290e575a41093860822f43d0e286d18ea93c0c190d4c43ac218cb42e88716590f5e90a04785d4443ad7887c94c0055843a68196bc4c5e24ef1053c874943bf21ef90afc9560cc70616e7048b85d9c12ce1f67310187a2410b23dd106509aa0ac707758306508ec24a50217270ed39aa0aeb074a0306005560e18021ebd177d90a0414f6167b0f3d82b543f960c2b0b158276c3fb61f3b060d8236c3e562a893b328f93411020c60b541c309c3c9a748317e68789c2a4e09270bd382c9c63aa1d26ba41c3004156277030f8882a44142e08e504aa85854e1824f030b3d8a1b418561d832ee653c0ed6067040bb81dec0c6d1208e51e3b9cc0af6077cb112449ac0e3dfa087d250e5cc0e12aa43030b0a9c302860720ed045e8afacda07286d0f7e5340e18020b250f9287964d8067ffd1b448239478ee3dd13f018318416026e02bf01c5cacd00608aab701c30041502154104a09e80ce6f21d26bd01ceb2cbcca178336e65280e2eaa1f550f0a8a642c40709670f268285af8071e070f268251ad80717cb0515824ac48221fcb0b15854ac7b426ffcb401c7f2c3c561f3b047d8e482c0070a5b17c68d742fffb0a5b17c68c222dffb57fd0aab82934113d57fd8f26821343aad47fdbea896dc497615bfd847c9c052d7fb0ccd334252ff613fa3d8d0b9a54ff641367e28b1fecbbec14f61e7b0fe5858ac3e761eeb1f1b557f610021e010b2e90fc2f3fb1f6133a4567f6e3fa6550b4fec7da4cb821768b8feddbf4bdfa16370edb831dca5f95efd8f938299c3f4e7dbcbb7ec2e643cb21da704538289c2f4e17273c448789ae5fb1f27297ec300415467dbd0ac485e243f120c49051b878dc156e16b70adb9d5f42aea342b24de829e416f209790fbc833e418ba17d70feb8275c2cee1d690f8982bac13d61fcb0f158326c19f6093b047d9e974bc524c1d05dc5d5f62e6e4a7d05098244c2d8a1fc504128ec44b62a69d93a5e9c2242cee174b045b85f5c18ba09d7064987d3413f20cd316fb9eea294fb407d062e825742cba09d70b3b877e43ad21f130575827ac3f961e2b067d823eca0fa08b73b8a874daa0fb0aa30fa68bb0280fb4dbd36de859dcef7a20db315e5def614f20b7904bc87de42fae355504eb85e0cbc5209dd047d8e9443ad17dbd8ed382e9cc3796dbd867c8a21a9b7b080111b58b5ac2b2a099504c9820543d2649f0a4decd0ac3f8a25a12044586f6100276bd0ad2876942d9e17af38c45daf6104e56bd8b93972f414261f13297a85e9c41b60a27265e98af648764a753c785f2f62f227fecae5edc2f4f17a4cbd8b2e8599ae97b16130f0987714104a75ccbc5ecb0142cce0cf905138a21ae17b66ed06539bf34154615ad04ee877e42f4e0c072c8e8269c144e691d353a87f14198a1ec505bc825e43a4e0b2724ce96f742a8a1e45261e948f419524a3d0531833ec15f61fcb061582bac14760b7b054d875a42ed25e29045187f6415920acd0fdc820c4bee94a3d8ac182af4d879523d85519cd249fba0a630ac19b0f6907a0b22a61ec2a8c2b86734927ee8298c2b06503d3d2e920f616f6403d0bbd540f61476163b201ec7f2c18560bab0efd954a29fbb0cfb057d87f2c18560a7b063d8f922b7bb15ad276e833ec15f616fb0fe5830ac2c560aeb051d82dec15360a2b065d89444c3ba1dc30ae182b342dda0b83065158776bc52665d05c1875a4ddbb0ca90b7653b76180215ad212e87f2c2e560aeb040d85c6c14760b7b3d2e978a411460b8305669437419521d690bb482b24ccba5f750b4d878843c560bbb24f65437610020c01065885bb411760cbb055d8826c1856162b0f1582a6c18b6083b0bf58776c3cea1ea7332e875a42c420b290530874542dd2168104a0922141872092704dc972742f1a152d3bf6831b441b60bb105c58780419262062b32ec7f643cd20bb8bd2ec2a8c2b5a1ec30ee18298c159a15830651509762f96085b0f9d856eca8ba15c31a745517615625b9d0b7682e0c2d925e290bbd87dec11f60c2b0b15878ac2b561f1b05cd827ac2a7209a5128887dc4b4395b9d8600832a467b6559d047d878ac115609eb12889a8a414420ac9053055676180270d10591909c42d1a17210a8a5267615460a25054282214190a09272f8e8298c3d86669d2e4e9d072cd3b0bab0bd587eac3f960c2b0b1582bac16f60a9b065d99474c6c9) (ReplayFast.packedGroup 6 0x8110f0052d2e154678d30531859f4da95434b85519f52e13460ae321c25b52e401a0ce2a6a5c20041962608b0e939212c3df20b272125821b417161f8b04258324c13260b9304498574c2e9616d30ef98268c3f0a0c2504829292e176208d11031913643a61424b845687cb4f4a6217504d182644120a174b06498334c2e661d7323725212e45f646651c908ad2416f6177b0fe5830ac2a360c9b067d877ec3ab2618b043687cb4f4a609a304c8824142e9608cb06498264c19a617330eb987bcc3d261d312372830942ea20b270ec29f832c3170cb1055882a8c1716178b0fc58212c1926169304c982e4c2ba616730ba5820cc16e616d30ef98268c15c60a6304c187a142d7a64f504b885fc41762099104828fa0cf3fa1770b045c2a8c2f0615f930e9822144bc22021117d9199416f6177b0fbd8ad243f960c2b0b15859ac3bd6151b064d8276c3fb60cfb05fd82aac2b561f1b0bed874ec13761dfb05cd87b6cd416086d05c58324c2e9609a305718298c2d7a64f52c055682ea9e60926b505c2ac41546152d0f969e94c134615710ba5825c419265a33049382214c01615a32c05c5af4f1a62f670bf082724cac9600b860082a8c2b5a0a63049685b0c2e8a7da506098ca3415017bf3860082a8c2b5a1663053185b0cece60c01065882ac417161f8b0425909cc1926099305c98249c2ba608b30ef982214e8ca62f305d885fc412e2389b0f2882924139215c9287187ea41502328d0b76830a410b962f38558855c43e0a0971256983094f6826e48aa79c3004154615ad2cd98598c2e7a17052dd98749c2f0615f930e99800c4bc22021117d91994cd0a0b7b0bbd87dec56921fcb0615858ac16561dab0ef58546c13361fdb059d856ec10f60cfb05fd85dac3e3617db0e9d826ec3f761dfb05cd8298c2d8642733b39c21b4a7a664730a968549c66b215710bca824b4171a2a6b11d6509ce2f161f8b0b498264c3d9671410af6952a2c8e70c010658821b4a7a6152d04568549c66b20bb10bca8574c171a0c930ba8828843aa60cd30540911843a615bb386589f6cc51a60c930ae982ec4cb6633a4bed9c5b8413222081300a85ecc3b260a32b2d9c5e2c2d261ecb1ea9566ceb4660c930ae9859cc2e9609a3057187cb410da178b0fc58212c2d26099305c9820cc16e616d30ef9972cc3a4e1e050b248fa0ce0655cb3865882ac4154617830afc9874cc00625e1101088bec8cca668505bd85dec3ef62b490fe5830ac2c560b2b0ed5877ac2a36099b0fed82cec2b76087b067d82fec2ed61f1b0bed874ec13761fbb0efd82e6c14c60a852119828b412e217f11b469e90417621d850fc298054134a0b270b48824243b8650e305c6568ce2e660a0b05c5821b4f4a60b3d2ce0508ce18020a8506719f6942cfa1f3d054097a142dda1e150a938cd642c423540b819c32c4112615d30e99859cc2e960bb104d18291455aa3cd524349d79440c63f9b0e9452f4ed4ea46f5252854f4e154616630531821b42d86087d05a2854b4182555d384038289c2b4e0a4d161d829b48dea0b8b1fe69758ac3a717830afc8328afda716e50ec18db2416aa1e8d0e9155b4e2d86087d0e91833f43c06093d19c852b4e15620aa305d5833ec17f667a4be69c21b4b9a71f2d04d183414150654d38a9e8758ac9a71df9279296542f1a70aa3101088bec19fa39210b5e8941c16f540d38efc89d74e4ea24f539b253d4ef8261da90aee8229c144e17272da9c5e9c3b4e52f5063387f1c100e5952a1a9c7ad4daa616e3247a5b54e13462a8d0bc585a4c2c16153d0bea5e54e192622eeaca9d294c5a120c070b3385a9c3d4e41538eda8836c14da74f5353a85e2c2d260b530b059c68af4a70cb1045687cb455c14a5386508b42419620c070b3385a9c694646f5184d9a9d4962615a70ba687a9c14da0b8b0bc587e2c1926169304c98574c2ce6174b05a9820cc16e6160b0f658294c8b266b93b50982ec491ea1f030491827b4db2636ed04d15b64e13c60b43103185564505a17a0a2c9c300415620aa30e93827e491ea094333898268c15c60b430f7682c9c413616ed0654858547cc20aeb0b7587bac2bd61fcb0615858ac2a5617cb059582eac3fb615bb067d877ec17361e7b0aad8b94410ba0a6305aa859f4150a08430f728a0241502232904b859c4e2a7a471384009f7d43d021d81041a52c4e14da2d6b05c585e2c13260c930b498294c2ea6170b0ba5820cc2c161ecb053a9584c91ea08010ea19c04c134609230a9e877b4106a1e813efa5584ed42656890ea18268c1a0a2f90b509c20041322173116cd827042f41421398ed85cc2f82764810b938229c144e1da70bd38789c100e1fc716849004c69464fe2b809c750ce79150138b998252cbc1940139a518b4242cce6d632df153f8e10020aa104d08201c3f8e0c67337a56f8e3f8e4be2b5f1c5b4cbac54be384038599ca7c70c670b5390f8e41b6309b0536934344f0a0b8b0bc587e2c1926169304c9874cc2e960b530b0585b4c11621e5d395496ff4cac61e22bb71c7d742dba16ecb371c33742efa1e7d0abe82d7468754ae39b00833ec2df61fcb0b1582bac19766fb0b671c7ffc11ae1d4d066f5538e2d2e1d4d0f335138e13a625f705c982d2c3cba6e0cb871c208cbb9150e38600858543c2a16ed05408310c4dd14f638421820b4121957638f5399d8e176a0aa6a3b1c2eac3f56086b0fe5858ac2a560a7b065d9a10286c715f90bcb5f58efa920bb0aeb1c2934aa296d638f2e9d58a9ac7628905d85d58e7d3663c8aab1c5b242e3965638fcc820042cda09030bf68207413462d9d063482d0c14021d28af31dc4a412461e230ea18240c1346174b046582b2c1926099305c98334c3d267514a131c2fb4aee248150fd45b18e19624d710b968334c15a60c930b498574c10660bb13831c5644c02950638ada9ff0c8dea309b268697f0c154e162705138329c14da0b8b0bc587e2c1926169304c98574c16a6160b0b699dc8cb7fa1e270f2c85774e3460c26bcd1cdbb46722)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb10ad39c3ec2e661f330459832cc1926169304c98764c2e961db30f65857cc3da608b10b4894d642a7250e30eb88d4c4eef570fbbdbd8836c14da1f8b04c985b4c1162169120115ddeed43a0955067285a9a8ef7649904d75edee3a4e09a70ad38eb2c482261d330018b64416f6177b0fe5830ac3ab609db0fed8236c69460ad504728f93412aa08bd1628585eed70243bb0f6e8749c194e162733758569c759630892f3282dec2ef61fcb061585f2c3ab609db0fed856ec19f608db1a519d60c15aa3e4d1f40822f42dda161512848d502a0f71f8d3fdd581eedd761fdea03dd0f2414c57fbb861387de4eb360aa7046698eec705647bba1dd8569af77769bb0f0056eee100271bb2b0e82b8413a21e00b1ddc3334134d43bb8fff9a3c4bb7773712cdd829b49ae216d304c98742cf37760eb0fda566eed8c61facb4ddc2044c57549bb859e877a2e377080106588c55414220c111e6882ec2dd7709ff1cd1855faed77441505d855aee2dda73490f9d8898411f95abba360833a4aee14abb843a98bc2e57716c50ee291ff2c57709d1050450aee3e760cfb3868572ee2d8a3b111e6a85d2c11960ccb0b348324c13261d930ad9875cc12e609b315ae9cd442ab15f3b855185f2c14561fcb0b15829ec2df62d2cbd9dc7e445b355b3b8633955acd0766550b99dc5d2c452268cab19dc2ac43df21dc30f22968ec16f6177b0fbd87f2c1856162b05d58546c19361f3b067d8a16c2fb60b9b0eac94f242d5217b90b7687f443b0616e52752568ee88761f2329e48760c15f616fb0615858ac15361d1b065d875642dda16a905dc510ee7242386d283e560ee626a0aa2b41ddbe6c2d4a1e250f92831642cb263db0ada87df4afb6154d3b7e55f6e154e08750f939f16c174e78db0fd385a9cb2d61ea6b1edc300480b67c5b20ed94b6c3f4a08650f3787fdc3a1e529b18ea87e34149a154f04aa909ac2b5d41db8658831743dba088f04879450489ca1e050b249c50479aa0993042282f4cfac552db85519e36cd6b60a3d0baf8283c161e31d5294d87e34149a4368bc6dc2a8c10060c030b01823b42dbe1e0f0f8782c8c63aa529b05bd8333c149a1fcb0bcf823ac19364264b5add4d6c5a12529b048754d6e86b6529b258c50d6e3f1a1e4d05268301c134e0827060082ac41546737906028543c2fee0a2f18ea8253c3b8608a305bd823ec3f961e2b0be5823ac19361f3b04ad90994177236490b0a85884f8ca0954be2dc30043f120c490b3b8575c3bae1edd18ea94a6c3fae1f8d05268d5541772366b04515016e154e154d1d6d9dbf2df371f2736cd53e6e18020b6d045e8760ca49209fd0b3d879ec84220c2b0b15826ec3cb6171d1e3b99ca2db371fa705339566aeb37154d34345566e174e48c922cdda66cef86719b05535a66e2cce162730cd5c66e2a9a3adb297e5866e180e0827374d5fa6e10ea5842af4dc24142ee16e9b86009846c3f4a0865053285c0419027c9b0b5793de48535729b8eda946e2a5371e050b2496c6a853777eb0f575f26ee2360875328d87fdc3c0a16492d8d87e343c9a0a4d04aa826bc2b5e0a5b0b2d8796c3f960c2b0b15856ac2fb61e7b1e7a87bf4130653ccad8dcde6cb0a273290b34857b484c60ab30f598324c13260cd30f4992944b6f1651b977d879ec2c561f2b0f2d83184f951711b85579fdac3d4d611bbdf59c06c81d608753b0d87e34be85761b9bcd9906c1962092704d3878142c920ccd20f89cca43f5216690f7c857b4164e1785317282ce49ac5641b8bc8822c415a6169305b997594124d701baff585c542d4e34a32b7587a9abfd77c790ab7825bcefd71db52b7555fae3df208a32da88328af7d7776b3154903ac2e2a63eb0f5354fae3c9a51b8b1f5d3bac199a54990f7c9a7ac3b6a16a72af5c30045e5a08e51e3b8965ce88569ebaf758836c8372470906498334c94a20b26af75d5bac988616a6a775debacedd766eb04d355bae2daa596ab375c793447960a6cbd75cd28c5e5a1ebd177d8da24134e4281053d859ec47960ad50fe5830ac13b61fdb0f9d8236c91d608cd2875523aef9623e4d2875c569cc1d71d2d0fd6503aebed61ea6bfb5c2ed49ed55f6bb3b182a9c9ed7154d2b5e5ddae2b6a50630fc6855343c9a0aa7043a87a9ca2d64fc2a9b5c5d2c11960acb06498264c17260cd30f4993b62aad71d4d36b1595ae15461e1b067d97192b2d751b90fc6879345a12516bb635911acbcd616273d35579aeae124b192d198324c2ce6174b3940921a2f4d70aa72ae98209c6d120c0706539352cb415426b8ee18256c609208a2b635c598c1a0a506b258c9bf2cf0d5446b8f6e82a9af0d716271b44981acaba5486b867d82feca7a5506b8b9e96ecac0d70cb10551856b4154e082706038329c3dba5a0b3455858943df20b272df298b94170a0bb10a93855c413224ad33e5587f2c135616db05ed854ec3d760a7b05bd824b4ada60a630b7d858ac19766aab0b768270c3f7a1d23067e8780c127a1d62b555c5b943b060cbd1d5a824343b921550be55c5b2c3d9609cb064985a4c13260893056987ccc2ee646e4b455c32c41546600312f08808445f646651c9099a1456920b7b0bbd87dec3f960c2b0b1582cac3b561deb0a8d8326c13361fdb059d856ec10f60cfb05fd85dac3e3617db0e9d826ec3f761dfb05cd8298c2d86602b2d158212c17261df3061287614c5e66fcb05d8568ae18020cb10558856b410da53d30a96822b42a4e335905d885e542ae20b8d04b8824b414420b0905408304c401a2a6ab015c574c19261ef3317283092df9708ad043682e2c2f161f8b04258324c2d26099305c9859cc16e608b30ef98837418495dcb8e9385e0c2bf261d3300189784404222fb233299a1416f6177b0fbd8ad243f960c2b0b1582cac3b56166b0ef58546c1936099b04ed87f6c167615bb043d833ec17f615ab0bb587c6c2fb61d3b04dd87eec3bf60b9b0f6d9efcad1970801065887d2c11960acb0b498264c172609330f4985f4c176208d10e98896943b22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b5054683274743550378f5382ed4a01140378ebc90322ffaf0bb5048f57f5e3c0a0b790bc890fd4184957d7a3eb876f499ad47d78400832c42e321f1905e082844ed761e00b1ebc2bac3dd61fcb0b1587cec6ca14dd7a46682002ebaf0c9305c585eb2cbaf17f318c689682f3af1ec10f005675e16165af50b855275e3a8e1e17062f82d5cebea72fcbf6bc2ed43c3d5ed7857587bac13d61fcb0b15878ac3e761e7b047d99222d5af239139e152b5e13461f053c0a54b5e89520800b16bc26042eca1e8104fa85fb410694cd7bc0a8268ae9af17cb10308c4b4be761fcb05618eb82d1af08010658874b4cace0ce924dd85b8415c27bbb05d853d5e2a9a59fcbbabc5c54ec2e15b52dab87e9ca6ad5b578fff8835417ee15dd066f54d5e194e162705339b55afaaf0ac90b9482a02daaf0ba70fff9955c91920866b2abc599c3e4e71572cabc7ffc3c4e1e5904335c55ecaa2087504139795c3bf21e26af2bc789c180e7275362b85b143b8a1fc51d88896d42e960acb04d38324c17260cd30be98da246f7d6c578f5385a9c6d120a6d28319a9d48dea0b8b0bc5833143d8a09a7064985a4c2ba6083320cb821542caa08cd384b8569c184e611532b382de4164e15270e9382ca43c8a1769057585bac3f960c2b0ef59410413760ae90b3e87ef4cad616ed0ac19558a832f4297384b9da5cdd2f1d2705bc8309aed2f5a9728b882bac13d61fcb230b56a5e2f960a2b0fe5858ac16f616fb386850a5e7c220c270be5828ac125609790fe5858ac2a560b2705bd85bec2d7657eab84bc7cec2d761fcb0a9582bac12561f690bb487a9c10020cb11b4485a9c14da5063237a82e2c2f160cc50f628269c192616930ae9820cca22e152738dd85b8415c20bb10f008818c184d5117860085ca416520a81059382b242cf21d26bb0bc599c41aa441732a85185e609242babd0bd800c41215a17860082bac14b640d10fb485da43eaa17550b5d833043e422de0ba0bc7da42ed216c9376e5105e18020aa30f899139c2f121f890624858dc2d6e1db7063b87db413ae1e590efc875a415d616eb0f75827ac3f960c2b0b15878ac19360cfb0f8d87eec3cf608fb04fe87bf48dce0abd05318778c3fc608a305dc87e34119a0ccd0feb822dc2e6e159704bc96c54877546e78551854dc137a08e305b18328c14721f8d0466833342fae08b70b9b8565c16f25b1528735139e194e1fa720735639e180217550faa9e7449c5150e7b9b888f2cb37540e785339dd9c184d5f678efc8765adecf468104b38f842eecf6ea7053c87f14198a1ec505bc825e4174e082706038d244aace1f8d0f2699a14185e4727067b5559e8ace1e26b2b3d069c19614567b4b39c9d4ccce09a6b4b3c2a3c129e7e671f0885f2c3f965b04bf33d56444a221eeb0b15855ac17362610b333d829c119a5267255d8f84494cf1d2729fe82c9aa4cf0aa333d385f2c10560a2b0495901043f960c2b0b15854ac14f60b7b063d85bec2d761efd1d408749c164e601d0531831f416c615c32f1459e9e7c2215a70e93832c48ae209fd0f7e85a9c3d4e34a30593874b4b76246f5104d9dfb41716178b1eb08324c2d261fcb04198e8742a4e41a7b8dd85b84b7760bb0b753d929c2e8e15170b7b879643bf24aa70f268e0ace54d4aa7b5fe82a7ae54f23cb3e53823349e4e159ebe53d70c47c224f270acf9ac9cb04e0b8eb253c209cea4e1f273b938301c69225f270f139829e3bf251d12e188f842be4f08cd23dd98eea9e4f1fff2edd5dc9e3f1a1e4d05269389a8e4f1df928e89b00c7c216b278658878142f22732904588334c192615d323a49170c176175278b6287714762225b50ba582b2c19260b93066985f4cbac67a270fc6879343e4e4e2786039d89e2b4e1e2704d38796481a57a279a489caeab44f1da90f939489c91926550a913c599cf04e0a790afc8309c3ffe542722138213aa84f1e053f4396cea884f5cc70e935e09e174e77c6ac13d809ceb06091f0ef7876d4cdd56027852d8256c3f961e2b0f9d823ecbcc977c78413941ecdd0e5bc732a85ef1e2eb25b3aade3d2f1c3f4e74c6a5e3c300415620aa3067682bb410060c0305018771c15ae17230fbc9d66c3c9a0a4d2e6382dec2ef60cef0f4f85e7c149e1fcb061587b742f960bab0fed85f6c858e09510f2882a0412e21e150be887632858f160d0f7290062b98f17590f029fa1cd07574c7af438589c4cd63d2b05538309c3c9a0a4d06539b00c134e60030603830042b4e7e9b221d85a9c16f6177b0fe5830ac1756151b064d87cec19f60bfb0bb587c6c828e668514a49cde43c4a0b250e9385e0ca80e16e504aa878544c8e50e2a0a3c56d43d4e56472d0587714fd0e5a46ab23c7894164a0c5904be8c022b48f16c50ee28ec443b5a3cd512da85d2c3e9608cb066582b2c1926169304c98764c17261fd30ad9824cce28209b30be987934149a09a729c3821d42d4e080104a4827b4aee20be90fd4833a415c27b70a9c3d1decbe860c07065899a143a4e16a70ad387894164a570930e982dec2ef61fcb06158326c3e3631710f535fa1e2c925cbaaf43c7b7442d56e87861387de4eb366c070b6287714762269d91c1596c5479aa25b50ba58332c15960c930ec982e4c19a615b305c59fd24136617d3045887cc418ba16910ba896aec3f4e53072b8382a9cd60e6550ab83c30042f120c490beb9eea42e6d6b07b70391dec8a0e15a6a983c2a8c10060c030b019ada4199e1f23051282dec705a17b8a283dcaec3c4a0b2504d382c9c3a4e7a030ee182924fe120c2936865b81e2b6a7631059391984194e0a670ad39874c3b863acb05bd87f2c3fb634e90b0a8991417196c07a94d8301c3f4e7ffaaa03c2ac42dda6a1d3d018e26c1472095104b882d6440221fd138715ffee3ffe086705339418c154e1edd30bd91dec2c4e1d2704d385e0c482261d3300199a1416f6177b059295c243f960c2b04ed87cec2ed61f1b0bed96184adf6150d04ba97bec694655d2af7dc300411ca3c77177685832adf7) (ReplayFast.packedGroup 6 0x689f85589e7bcee3e093d37379e1dcecca17e105788760ce185771f8600832c415620aa31235820fcf0ee7665067e85ffc6d921d831008821f417fe3ab50b608588418420a210531877fc14920afb04fd857fc1856152b0f7f879ac1236086b057f832242d3208ff04b885fa42efe15710f6f82ec4187e15d30ee98324c2d260cd30eb98282c2aa61d310b6c85f542c221f39065a8277c3bbe17df0b1f875fc2a7e097f0b9f831fc197e17bf0f5f856fc177e0abf043f87cfc2cfe1d3f0abf8577c16fe15f50fbf87f7c19fe09ff0b7f5e7be18020cb1055882a8c3ec26e6f1235931bc107e16190f0c9e1dcecca0cfd065a82ad43daa17ff064c82a64149236c91008821f42fbe09df05ef82ffc14420a63051f877fc15f609fb0f1f857fc1856152b059f87bfc3cd6086b045f82bfc191208ff04b885dfc2ae21d7f05d8879fc2ba6087f064982efc2ca60cd30eb9826fc3dc21d310b6c82afc3e721f3f0eef85afc8f6e1dbf0aef87efc2bea607b053f5b9be10020cb1049e8798c3c3276650524880443bb216c10eb985dcc1926099304498574c18664076a637c200418020cb1055882a8c48d616193b32833f415322011043e8288414c60afb04fd830ac2a561e6b04358322412e2157105d88574c19261653050587b842f0215d4aed7c29ec3f967d8533db5d6be2aea7eaf05ab8763c719a1791045885b4c13261f8b38f8876d43c3d7eafbf9794abc3bfa1ffd0b8f8335c189e169f0eda879342f2251b90ee29b222a55f7caf04d358abe2d8a41b71d885f2bea95e74af0eda8547cb15d74af8f369a2baa95f436304c7879343b6a79ecac57cd28cd15f70af29f58309ae15f16c50ee2820946d1252b0bf97c581c150e0a470f23876d43c9a179122d89acbaf65f0ca1040398cbad65f0a6d0bc585a4c19165dc2b197d3f3cb25e792f0af782f3cf25e081f05f787bbcb45e1e8ebc97c21d4e25d592f8b539a4be10ea492fad788f742e25f0aa32d788aa243eaa1f3b250e833943f9615a30b61855ec16f61e430e91568be19621e570ea7826844f0a1e4d0bc88224c3d260c9304c98594c19a61fd30ad9875cc3de60bd30f598232c2e623b112d5b8234413c25e9b05d853f3e2daa34a30ed385c9c2f4e0c67061389e1411261e9306498264c171616cb04658ec443d4e7cd30e935573eb6ee0c070fe38319c3b4e0c270fbc8209c2e4e17a70b538201c69465acf065093f8ca3a236893601903143d4d5acfa5678da246c554acf8aba88084887650b72abc8b1e4f10a0b7b0bbd87dec569246650f5387f2c1856162b0b35877ac3c36151b064d8276c3fb615bb05fd82aac2b561f1b0bed874ec13761dfb05cd87b6cf09e544f0b628771476223cd512da85d2c11960c9304c9875cc141609733f279793c3a4e5be50aac8ad72fc9f5a2704935793e10020c0104429e63c150216c10f0a8780416921fa90b34830a43dda09ed0ef685bb4106a35410fb0859f45ecd544fbde39682cbb964d4abc27c300415460825056287e64a50215272232824942e4a6d8f0e939e63c2f060a8131c78568c651a4ad3067e882d43fd2389ab1c7c2a8c96960a6311fa9602adb1f1759319d82c9cdf6e41b729e990d2af31f095104e49e80ad31f0a2728c787964bd1d518f85b3877dc16ee0af7244757a3e3bf2668f045387f1cd11d568fb53a85cc2cd1f1dfd0bfe87ff42b8e0c972069973dc19ae169f397b8313c16f21e4d0bc88583c2dea1e050b4582764172608f2b447c769ca11d488f8abb87bdc811d508f8bd385c9c811f670f053c8d244180e1e270413973dcdd2d670f84039ffdcd21e450f05cc87c942cb21e5904be9fff440c217670fbb82c1c3cee44e706509d60a8a1f1e270efc96ddc2d4d690f9a489783c2b6a1db50603823dcfc1f082730535783e180e080106138789c3bf208273b139034cc14e5cf70f2692bdcb86e1d27353a9a7dc2f2259d71d8885cc44722174b04e08324c3c02088b357b5203e11160c8b064985a4c2f164708bffbdb3dc6922082706038789c3bf240d33053856d4b9ee4af706139a7dc3c263b110ba58324c6d121d270f538314c19a61fd305c59a84cf4a617acb4fbc2004ec4e36890e93970dcd4ea0a6d2ceb85e442e62178b11c8827042d261e0106459abde2eca0af4a57bd8bdc184d72f7ba6b8f844fc2962f7bb759d89c6d12382aae7bceb2ced2d6cf7afbb82e643e4a16590f2c9fff43cee17670fbb82c1ceeae087506508aa2460027582afbbd9ddcaeee17673dbb87f9aaeef6b772abb59dde160e0c473dbbc77e4b6ef087527785adde2d4e08750f5e87bf49de260a70f3b94a04f9625f6706509ba9aaaef0cfd053d859ec3cf61fcb0615858ac2f961d5b04ed87f6c3e760cfb046d8796c3ef637210efc87ddc160e087512a4929de15aa3e4cb93bc21d411ca08bd3681509de2ece1fe70efc821d483e14c7790b59dcdae8ef0aa304e185b0c68d944779e3682a8af0ef54b733db85bb43f961fbd053d833f2c0ef171d0b76501de3c027b3b05d857ede946e0b96b7dbc2e2c192608930ae99d6dacf6f6ab7055151ede1002093f0e9f85cfc2c7e0cbf061f87afc3dbe0bbf0bc0821fc3cfe0bdebadbc20042f161f8b0b498264c106616d328db82644a9c951b784009292c196141b7840085d2c1196733b06498264c13220cd30fe987a4ca9c95ab7842c9cadad56f0cfb2435901eae56f1e05201b85924682a1dd90fc2833a413461e632c84552de154608bb065d830ac2c5617fb0b7d94f4cfa9550b7867d85bec3f96162b05bd832ec47c2443abb9bd64dc866e3491053387f1ce66e1d6f3f6b9275ae66f5763284654cde8dea4dd6b19bc232cdd1143378553832c4aa6e1eb104d88eb6ca9e9553786338201c75b64f570613564de2f4e1727051395d8c154e723704538319c3f8e0807296b8224c3d260c9304c982e2c119671f13744528de10b25a26b91bc7f1c846e1ec73ac4508de100e08a7281b570de11261e9306498264c171608cb38f89cd62f06f0bb50417560de1382)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d7105368334c15a616d3064985a4c132615d30ba587b2c3a161fff3cdd832c5d282172d059692b5c176198c18ad38319c2f4e08270f93add043bf21e5960608301cc7767e0ee060c56d4180e09a7353a89d74199a7275308a893d4164e48c12c1d6dd06f43a1e277ca08229cb62afb410ada9574bf68399410e9685cb4165a1647065887ffc2c3e0ccd70a087be42bf20b4f308a8334c15a616d3161d8324c2d2609930e938574c2e9608330f658742c176209a30fda8264415067aa8fca0c2e642cb208a73f2766506114ee941ad8a87eb417161f8b06498264c112615d335f178506cd0a09a6d0a0c3285710215b5061387c9c180e08277b2098eec134e70bf1a517d906affaf241053c877e43df215f904538569c3a4e17912e088224c19260cd30b9887b44164df2418ad387a9c3a5ab84105cc85e9db88208a70633ad2043c4ddc41aac88d28cb5e28a8131fe8f9843ed209273bd885e642a4e72a5169587cec44c24f02dc20cd28c2f4e08a70633ad20418020cb11a488789cc5e263fd0493a8a0515023e610fb4829254302ab810b58833450f020c930669aca042e6216c10bc882a0415921d26c3c0c574c60eaec010bc28549c16520b26d5c0c32c5ab021fad05c585e2c3f16084b064985a4c13260b930ae9859cc16e616d30ef982ec4bfae1591253387b442e61d5818400832c42d8a1dc51d88896d42e960acb064982e4c19a61fd30be982ec42b2246c30b9887a0413821e00d0c0c20043d82c681414085b143b8a3b1112da85d2c15961e01064982e4c3d020981066985f4ccdfdc68184008300419a20a1159408549c1926172904499974315030aeb17c69dbb36503080106298334c977e17a0d140c25e416f24a66c140d73243f5a0b8b0bc58324c2d26089304a9820cc84fe1610da40c9e1411261e9306498264c171608cb1d8887eb3710308a7063391ffd11020c26d440ed00485fe1e00c440f8004affad401237aa4c03210308010658af00414da2d6b05c585e2d46020993064985a4c2b1615d30559820cc3b661ecb06749c18cb9fe0bb10f0085cb419a21ec10ee093b243e1a0cc53e2085cc416ea54a8c980c569dec021ea6d180c200419620b8b0bc58324c2d2615d30605820cc2c160cd53831a300417621e010b96833443d82ec00c280c200419622d6b05368264c1716178b05458324c2d2615d30559821cc2c1608e95a00878043d8209c10ae0b38042e6215916e0073806178a0cc5058c7d80610021d2d2dd89203c8a2a77ed05c585e2c192616930a8587a2c1496174b0b0587b2d68021e010f608770413827abf04dabb0043b7a4ad6de00c7f14b7fddc0185d885cb5d8030cb105d8821149d918c01840087a04fe7db401b16b82003a80308010bee87f74107a1d9f0a8f874b4b7620b8b0bc58324c2d2608930a858582c3d6a17d50f609aafbc0031f270bd38a14c8dea27851a488209c180e09a70f1383334c9a547ffa7e187c9cabfd5bff84008584c3c261dc51d8885d2c19260b8b0bd69bb24db92159126fa557fec77e51ff1a488569c2f4e084d237a89e14184d51ff8bd38309c3c9a46f52e08877e4ab220c0704139c3facdff0cb10fe28ec442e62174b06688324c17621fd3236150bfe10021ec13d5f573fe10020cb10f40826042b0246c305d8833442e620bc50f62827a2e1ff17a7353a91bd42d4e0801065898ff4124e15a7061387a9c3a5a77ed39df8b5ac18da099305c585e2c109609730bb98562c1926169305c98254c15660c0b0a858292c10661db30ef982354f4fe0bc50bcc99efcf57e1e010f40826048d864212bd3fc2004c8fe427f0f5a85ad42b7a1dc137df509fe10020cb10f60828443c020bb10f4091b0ac8ff08010674901fc3d8267bf0f0087b143d02158104f4501fe3d6a7abf0ade9befe3dfa5b2922b897f5c3a4d67bf840087b042c221e01066892efe13021730b9dfcec44ebae174ab1dfd76fcab7e1df930df576fe3e4a16a704d383334f42d55bfab5f8269c199a492f04f782fbc3cae0a4d237a89e12c37f1da90f2c8269c199a4277255f8301cae4956bf867b87ddc199a692ebd5fc20043b825836b55fc7a043c014abfbe5f87b9c3aee1df90f2c962faf97f54bf0f92877e419ee492f0fbb552fea3a21e59067b9e85c3eed58bf85c385f3c10ea5f3eb85fd110c7ba150bf8a86823343e4e5d3ebf9fc76043ba95f3faf6b970c4867e1f690bbd823ec49ea0c2b0f1585dac12b658e7058e87d52c67f7cb1177d50cfeb42e2f8d29e8574fed31e1da922ef82e643e4a1659062c9fff4e87e15b52b1f832842e4e1fc704038289c114e0c670bd38769cfc9d563f8baa87d546946161506728aa243e7608bb0fe5830ac16f60c7b045185b0c18fa56baba1fc301c104e172705138229c18ce08070fe38249c2f4e1da706139e09c4f0a08930f498324c13260b8b04658aa34fd3616a705138229c18ce1527049385e9c184e7827065093f8c6d1239a50f535177e144e08a72ae7829e4114a16250e9287be42bf21fc73d9785c9ca8be1da727af856d4100e16a72d7892aecbe860c67060385e9c184e495f3c978209c134e1d271c159166ca5021ebd177d90a0414f6167b0fe5830ac13b61fdb0f9d8236c94ed4f5fb6af92d7c103e0bef0f2b87bbc3d1e1e4d3e5e52d7e10ea5f4306338309c2f4e09a73e5e8749adabf665f04038301c2f4e5e5f0b53821d495765f4324afc749ca6d63b1122cd8209cabd65280af2fc259c3cae5fb7043a92aecabd5665f8ae38325c103e08752d7892aec11ca4f9b2af5924bc78ee20ed16768bf3457d67276aa2fc5b5418ce75af0ed39fabc6946080706138749c2f4e0c07041382c9c3d4e4bd331579513c158a09c50fcc82164a50241b737db8549ca96e5daf1780821b42a5a08ad0f968268c2cc6486b0fe5832ac1356081b052d85b6c17b61ebb05bd9d27cd93e7ed3223b85bb4e8ee16150e9182d543bea098d041d830ec1856162b057d87fec7ea16c9f862a85e54d13d749f865882644176215d3064985b2cb9a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x427f049195224176208ad0ef697b0c7da19491e830a4383c9230cb10e96bd844c786090304f69f724672208c505d8a1084142267bef848c2004196209a7053a8c24411ca15a70eaa8b5ad3f422c3b0e9682f94132677ed06368562cbac60b8b0bc585c343e1a09c1064985a4c3a860a31066885e842e96083305d887a0413461f050bb864c462ef215790e939299c164eed1147506f44641368ea13f14bb4466f1a0aead688c5c5418ce17a77c888244dca21d511906da08832a230c677288c2a9c144e20db41108309bf223ee117e1082b7d4a42356b0b6b94cdce3f98911a37a95f0cd785b111d990a2c83a223094b20c48552bc2230c27067cac38382232bcd13e68d274a9c60857066bae383dc231fff0ac482eddf8420a76fb08c248c3c460d032ae165847bdc2e611e1f0876a5a7c2ba110403ae3837423309b4db0b1f848dea6a750536af284c66e0b8b0bc58264c192616930ba98562c12a615d306058794c2c161ecb6ff0b4a84bac698110e9698f0c1a06df212a54823143e0a850133dfa10833023080106588335521028c010f0087704138217310ac882ec43dc2172d0eea875d43e19dfe1d7f08255c96265d62d7f0c74b491eadaa10ea18268c1a0a1563061391c4dd281c7e18400832c43cc209610eb08291c3a5a0c6d05c58324c2a16174b21a974f8610020cb1058885c458dc1c3e18403afb8461362c9b40f0820048dea6a75319b829b57942afa104c982e2c2f161d9705458562c192616930ae98542c1496160b0f659758c962608f70e9698f0c1a0654a94280aa20303c30b675f108205b7dc31fc75c7077b862e2a08076c708200419620c237d7082c442e221eb104d88225d8dc31e67067c95a3bf5c3d4e104b6b8b859f421fcf0e9685f9418da1f8b04c987fcc2cbacea0f170c2004196215cd38f8943d41716178b064985a4c3c3e08930b0590295180279d6ea70c319c3b4e17275c7069386c552ca2105758de34c7adb8e18489abd83b1c31fff647085edd4c421676e470c7ffc10ceaa210b336c3862c4ef52132a86438710c20aeb0f7587f2c2c5617cb067d879ec95c63a80f7b0c7d251541af6186118ad64caa216275bb0c209db6c21e590f13823e476120c276a30be1843d4ddb61f5b0a6d8619f20c26f5b0c309c3d12e86105d38329d5ac28261060387c9c3f4e1e277cb085be413f20b270e938d28d4641ad6185338301c3e4e1fa705538269c9ea60ca57cb0b5184694653e2fcb0c789d0cc21ea70eda829b5cc426a75184d82e2c2f160ca7053382a9c192616930ae9859cc2e96083305b987b2d84c21d2755308269cb6a641531b00832842df63dc12571619862bba0aa6fd30c30042f9615bb054082aa410b9aa618eda9203cb3ae309b356b9e103a4c315a905b46498614c636011a5087bf384c398616910609869d86cb2113c28c72c19a60ad3064985a4c16160c8b11c8a9a83a8c36d6313c28224c1926094b0f2e98f23f0c31db5759090f8bb0c316bb158066186d7260cb0f430c5ed5ce421e89299b621863ed217690b648a4b3a0c30c010f9d85aec3f96152b0575824ac2ed27d570fb467e8618a629a105296be8611f2aaa0e7d0c5ed5ce42bca16ad0b9e848deaaba0f3d0c57142f8a36a10ae98324c129616cb6d50859743c45aba196b5829b46136c6a104c982e2c2f16165d0f6285c2c2b160c930b49829d41816160b0f65aba8419aadaa158d08288bab4308010b329975de3420a6d237a82e2c2f16165d064985a4c152a0c0b0b05a7a83e34317c55a506c6861002fea104e0878043d021d810bf682f53fd43080106468770536419ea18bf287705b641aea1ed509f2239d431e65054a63a86180217690fb49d05c11520ac9140069a862e068520e350cc26c2cbafaa18f119c04c1245daa18ea19c04ca9a609a2d550ebc846d42ef20c550d8aa43ed24ae331eb74a877942b4a1184da0a841a0663c2c150c588c3a868ca0de50c5d2c15960c9305c982e2c2fa62ea0c650c268d7142b4a18b44857146d4215d3064982e2c129616cb7f906e2861002309b16b5829b4f08209930bc5827b43bda1753054585a4c13ea160b0f659e68bfe43df2132e182eb3be4316230ea19335bde431e5d54906bc8617a617d304c982e4c9552a12105659c04bce4317b543908da847c3587218ae98324c2fe62c1aed90c335536438c010f007ac879a4236a16590e048417a58b218b2e9e103e64376e334fe6cc86129647c30aa564c8611065d81053668c862c9a0883184d8588c14da0b8b0bc58324c2d26b520e690c593522418d218489bd487f8421666da90c5d2c3d96f920ca90d3b0ca5ae5036d290c7ffdd24208eec290c2d9419e9f9218f8182d0c13460d052a697a487f8420aeed490cc26ce5520a6d0f1182e2c59427012c890c29b502421f8ad090c552c3cba1e22c090c264c2e064aa8df10c74b418da1e5d05c587e2c192609930ba58552c955270130f11798867ad60a52d310c308dd441c6218551879ec2df61efd3a98827f3344352d728047a8862c4eaa219d84bf08394430a591e2885da3e4431fff27ab823bba4430b7929b58ec44e535a2218bc882de411618221a6eb93d5bf8431f13065387e9dd8419c21a7ab87dbbd8434c770b8a87b74174e0a67285f87f1c100e1da70b938289db0418421865882ec419a24ec8ec10e8504184e28534c60855d43e4e0c670551a7b042b6a4fc306038209c2b4e17a7045387a9c6c5668152d8a9a9d48dea66eb0e968d2443c4e0b8b0bc59845414f20bc5066287b1416f277ed064985a4c164e1d270f1982acc10e6174b0419876cc3d9668d70493823a43e9208852beb8549c3c8a0b290eb482bac2dd61eeb04f587f2c1856162b0f1582cec3e760cfb05fd826ec173608fb3b4b8269410aa38c96f608298c2d7a15831c83981dbbd83601d21a467b062f4e0c0704138229dc5820a7905e287f14198a1ec50fbc825e416f234910f1382c9c3a4ed2c129338249cc55263d71f0889443a58362f11f08a8a03c58323cb1c158569ce6e2) (ReplayFast.packedGroup 6 0xcbb0b1585bec6a0deef1d5b8b23c43e7608bb065d82aec3f960c2b0b15878ac19560b6b05758296c14760a7b041d85bec3bb617690fb49dec4b1cef571060082ac415ca1d950540820a49b860b215a78827f42e6a3601063882f8369e30ab10551be3c4179a7349257185f8c3df9f8f18ad682e9c95c6c6210f3a85e342d99c8f1dfb887f2c16d60aeb052d85da43ed2f3213bd8820a415ca9850dfb8c3005eee20ce5057285bb41502a77126e17ddc62a6a1d35045e85bb58ee2a77185d3adac38ee30c010bb487da472c21f9d0bce82d05f4c1ab718fad8236c19b61fcb0615858ac3e7616eb0b2d859ec3ed617690fb4bcc84ef6208290b7682b951ae395710eaa7d5c63aaa79d14c28755c6174ef970cab8c7e742b3a3e61065287bf30ae37fd754187e5c7a2e20c0754b88789caec6d130d4b8c789c2bba09a70413ae645e361d1718ed4a71c4180ec170d0b8d930d3c61c171d6388ac04cdc61f3b045d832ec3f960c2b0b158206c2bf6083b0b7d8209c18020aa304d3bc6c419421e550fca8309d7262d4610ad38749cd2520a636e388249c3d7a0885101d9d99455ea0a211008771c610b25f28ce38cbcb518e2ac718553b31c78a621ea6c638c309d7262d461060383004156209a70472b1ec43e22089105488585c11ce174d04aa85855bf6216ed06218583417b617db0fe5830ac19f6167b222077ec615461f3b045d832ec3f960c2b0b1582f6c14f6083b0b7d93d8d24c1c7b18551bc6c42b4e1d27065085d3441daa53104aa8f1dc898608bd055e8249ca50216151b008298c815244e30b7690c0ce4ee0ae304c987cc4117615270bf1857cc1196175106158268c19d60a9b041d85fec2e0a3415059382be45209f1b18472a5ac42bba2f2d0eaa8f74461220ccd0b338309c2b4e1ea75b58a3ac59a620b26c758c5be4a8c2ab30db58c2bac6f1a8a80cb58c789dea42dab117968c244184eb9310ad376ac618020aa3062e8ac0419ba0b5d337187cec11760cbb0b5d87f2c1856162b0a958296c2bf60ceb054d85bec12560c276c98b51842b4e1d270ba69a4a42aaa0a630f0a82b8c15021681685887e64a50215270f5e911dc4075d0b1f0589e2a44f09e0b18400832c489c608b10f989404c2ea20c9304498574c2de61e01200a85f043ea20b2705d882be42a8a1fc318ad821e42c8a091904d47acc62f6adee0d598e8cc43f96085b067d82c546c021f9d45408f98346630aeb0bb487e74162a0c5b0615822ec15f636011eb0734c63a5ab530c698c7a9c176ab850da98c7b442e8648f53ca98252b4a631ebd2840714c6176a20db4d107e4c63b6a9610dc98c7975b263e93113c29798bd26308930f498324c1326094b0465bea83a2639dd14898c301c3f4ede31047c8209cb2aea8310f13778c6104eee30cf18d4b5cc891ee31f31882e642cb2595706138249c41b627852f94798c70862a831062e82a8c3c4e1ea7106db444534420923055385c0ccdc62b0104d387cec19761fcb0b15829ec2bf616fb0613b51844f0a44f50e9397834d2521f9929408298c2a4e1ebd043e85bf308630ca706038209c3e4ee830cc18ed1443aede83185d3b20c350631da97c28720c77fa21da70453bff44144e1fc70f1382a9c41b652d73ac47ff463b52ddd0dfe8c5c55fba208a70ed387f1d0fa20c2704d39a9d441b60a270f1397045964231cac3e8f0f443c4e0a27061393f0c2d4e2f2d18488569c5876633757908264c3d265c112eb170f462daa0a274b087f7463b521da76ee8c7f1d20a19dd1865087ffd0ba215fd0b5187a8c3d8e15c7064b82d7c3ebe1e595a28617463ffebcd10ab4a0b4563a209870e97857742b9e4f57042b6c7463ffe08a75b688237c158e16c70f8b82edc10be095f0aafa3b447c2230013b7163b463ffee95104776db462bba86d10b308341c168e08c74b2861b46100eaad10eb38245c162e171743286ab4765a20877052f8757d34a1b2d1f16887e7c93ae1d6ef168ed14417ba09b7562860b46129a1d4d1e166f3463ffe8d515ea8b4345a9a216e70e9785cbc3cb280d0ea68fe3443ace09e7048b82c5d28a21fe6fc68ffd44114e595757a88757c138e0877052f8307dce42e610e868c2fe4186e1ecf0b17824bda8a180d1d7a8bfd463a9a0c4d11e68b2742eaec110d7a8c5c9c10020cb10453b1d442c021db10fa3a5844108dc751f1a885c5516a2cb5105ee826dc3f3ee6110bf772d463b4eb450c5a8c7ffc176e085f04afb98443fdde3518fff943d5d8a2f85179108235b7aa30d070ec385e1c168e08c74a288311b1aa31f276ca887534d9c61e59056b9430c81861f5705d3ae644590dd9518403aa544caa1e951ec2882c7b52a31e59552885c9c114ed6510f6682d1c122e0cb7052f9c7c573220b8b0fc5875bc19260993044987fcc2cba6bc30f0f75946180ea650cb28c7e1db0a21646d328c299c104eb450c328e694568a20be76c288305b34a30cef6c2887c7b54a30bdd066385c5c136e1e2f0fd787e7d38a217cb0fe5829ec4e3608757a2887dbb38a33e117628e70843eadac518aee87dbc129af451ec288747b68a31f277c28751462f9e945195aca5843c8a316150b7682b54117a6e80fc28c2e9d20a1b8518b8ab5443b0a3165d44886614618020b6b0fad854d43a6a1ebd045e82d04105190518453b014456b2f520e028eb44418ce8d217a908308c144e17a747c885b55cc218f91d0c8a164533220a7904fc85be5ca2216a7043a8bcb4184e1d270593af644134e309104728569c3aaa2d6b0ba187b4417ca09930b858562c9951bd9184008836cd4ea08830bc8a88842e6209c10f6887804b3ae480f11c8876043de98591855385a9d73233e116cc8cf8ac957599918b53a864583220cf90bbc855e44fd616570fcb821d57a21a1918aeea544383230aa7061393f0c5e5a1ea72ceb9203c8deaf091353a829b4cdd60b8b0bc587e2c1926169304c98254c2ba6174b041987b2c2a96e49111c8b0a443a4e179149908220c3bda1ef4e148c32c5dec209274a488549c2e06))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc648f1a4c7ffdfa9215f704fba9923fa93d8e10489ae4c4caa2d8e106118244d6a9216d55bb06d5269f861f2754a487e9db1c20c230489ac1258291b949d4a4b7923b2930aa76c708244d1a61a949ec7082e643cb22c9b053387e9cb2ae8149432482a9b8293e64904b760527b1c2091304a6a85c3bc93d8e106118244c194e094d5824856d580a21e26eb24c565d0c921656f324c5c9d4c9317a76324c769d0c930a27040387f1db1c2a24905cc879642cb22c9b1d848229db1c20c23168492b0b449308a70ed38319da89208756c708308c5a121f276c708308c12263b094824751267612f8496c708244c2d4ef9310f537e12656b2d8e0dc24c5f15c221d8498fff82e1c3dce163704e7854bd30620b2ed824c289c114e90498653ade2414f20cf9047c8789c174ed131060395d8d171215dd37b38259d2621b789eab8855d5a7120ba76dc4a548475b69dd15888823dbb7130aa745c48301c104e3e1166c462e261256d9910a95b6183a713dd895ec485d1c2a2e0b6f42b8a54842dedbd89abb1a44c3bb13ed890aeeb3623db130c074ac4b36263c4e4ec3061389e143cba6d80cac4c209c15620aa34f4487f345e5ab6b16cc8a26241976162b05ad82b531313a68948c483294689eeff0c8c4c5da43ed20ad53bd890a042dda0c350fce875533d13ae8905d3b66435d130ab10551a58243b9a2f2d5b58a0c258d12a68984fc945c38d130c010551856b591121ebd52709d8a485020ca50e9291d8ddfe22efb319f87f2c2cf61e7b0ef5833ec1856162b060d874ec13761e3b0b66b6c2419ca16350572876542dda16190f0c82a042dd21fbd1e7dbe9842c5a3d2ce444f7c24194a36010bb487da419f677b10fe585bb416d61f9d6ef887553be13eff10fe58756c19f638910b3d879ecf9620c2b0b1585dac11b61d3b04dd878edbbe2db098eaa83004154615ad3c4085b341502e4510b0a82af42ec616ed0f6485c7306130c01055882a8c2b5a1f3b065d87f2c2c561d2b0acd828ec2a760a7b0b7d8d804943a4f03177d827f43dfa15a3137a824d4146a1fe30f168755447ea1ef104fc85be4f1020a81056082924124e0b270a938749c184e08830bc887814170a23d4cb04e87c4114a0ca50b128749413f216f953b8b80243e7608bb065d87f2c1856162b04d5831ac16d60a5b051d829ec3cd60ceb0fd585bec5df609fd0f7e822f4174e0c01055882a8c943a4f030bde85f8d60120ae50f1a82a0410520b512c6182da417e24728d804e61443aaa7881693078026174e2f2d23b1bbfc43f960cfb6bf88f6347121eff185b5829ec5df670416ef8a35c4e181d7f18ad682cac3ab609db0fed833ec3cea38910b3d879ecf9620c2b0b1585dac3a761d7b0efd878ec2d9ab5f16ef8854d43aaa0abd7228777c618020ce5057285bb415020829055482da36be30c01055882a8c3d7a4bfd0a9a85d043bc20ce50eca82a0412e216ed0b2185f4415520ce304508298c178655ecd0f8fbbc4c7fabef105d3a93837de3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8cc904a6bdb24146e1e2f0e9785cbda991f6c9b2a8aeb25b1c28cc904a682f742b6e1d5f732485dbb7593aac9055b876dc18ee9cc8d564f638519921d4d056ba0b25b1c28cc904a687e7dcc921d6ec164f638519921d4d0faba7327b1c28cc904a687535ac918cc985138229c2e4e94c8ea64f99242b9d94c98bd38319c3b4eb8491d8487f1c100e0a670b1399544174ef0c955a487d5be193d8e10489b03243b52cc714da4b59238193bf4955a4b19242cadbf498b8ab5d25ee920b070ebb85d9d72921f76fba4c7964180ea748eba4f6384122616d5759869d27b692ab4965a48259dbc921e56eda4de0ddb0919b49eca485c55c691ab49c9a4b65239693d8e1048985b55f262eb310ab764d263f4e) (ReplayFast.packedGroup 0 0x7ffdb1c2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b50 : f 50 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 99, 101, 123, 144, 152, 193, 206, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| neg 49 ||| neg 50 ||| neg 61 ||| pos 72 ||| pos 76 ||| neg 96 ||| pos 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 101 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h101 : (2 ^ 101 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h99, h101, h123, h144, h152, h193, h206, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 101/2=50 by decide, show 101%2=1 by decide] at ek; simp [b50] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b50 b61 b72 b76 b96 b103 b113


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
