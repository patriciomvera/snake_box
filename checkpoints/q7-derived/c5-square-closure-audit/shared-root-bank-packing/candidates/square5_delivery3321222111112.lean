import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(0,false,false),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(60,true,true),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(21,false,true),(60,true,true),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(21,false,false),(60,true,true),(0,false,true),(48,true,true),(25,true,false),(59,true,true),(12,false,true),(31,true,true),(55,true,true),(31,false,true),(38,true,false),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107132035269)))))) (.fork (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59929625501773) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 114912724033677)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65427317907527))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 141302345490649) (.fork (leaf 123710025179297) (leaf 141302345490641)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4358455))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4456921)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c951638c597468e30a5d1238c2fb4406138718e748a1c67fa230718e4a881c617da3fb18ffd8bec62cba37b1842d8571a4f6315b51dd8c27ac57631d7304954cec62ce623b18eb98f6c614d62db184f58d6c62bba25b18a218588a73630a390e6c4a6c63ae609ea98d8c90843c5121b18b288517a7d631e931758c58ec6d630bfb1358c7b1c756308671558ca74465631e291158c297479631ce91658c5c7469631c951258c70cc29a538b18b28822fa516326311858c2ac441631f5b1f98c736c5e63169b1b98c5e6c4e631c3b1d98c271c4ba12b318ecd8ccc617f61c949198c210c17a53d318f498b4c63eb635318e6d894c62d3639318bcd8a4c6387631318bd3884c6138e3e318f148b8c629a636318b8e829724c6314a117484e8c63a562a318fb98292a64631d9b0a6d488c612ca14d29e18c797458631d951a18c5e544863145f1c18c5fb45063165d1818c8a442fe920318b598534a7fa31e9317e8c5c746fa31ce913e8c534c77a31c9515e8c5e9c67a3169b0afd48f463b361ec69ee8c29745ba30bed1ae8c5c7429a525d18f148e74629d20a5c94e8c7b1c63a3086710e8cb8042cb93ed18f2e8bb462f8e36d18ad389b46167a3ad18e498ab4615fa16929968c797445a31e931e68c560c59a317831a68c7cbc49a30a6f1c68c27bc51a316d91868c5a6441a308a51fa8c71945ea314791ba8c7be44ea3087b1da8c5a6c2cf52b518b86824fa66a3158511a8c5dec7aa308fb16a8c5a6c6aa31d9b12a8c2eec72a31c7b14a8c2ae4177131518f2e885463a323e518f738b946126e365185c7899462e9e3a5184fb8a9462a0a32518e088894673823c518e9c8b1463b3609ba9a28c200448a317491c28c7a0450a31dc91828c748440a309e904984fe462b4a2f918a62851126f2315e313c8c724c77231e5d15c8c269c67231da711c8c5a6c7b23179b16c8c2a6c6b231dc712c8c56ec73230b3d14c8cb28463231dd910c8c22e47d230ae11748c2f84128136918e2a873d24d2308011d48c5d2455231d111948c2c442c61229191f08721a79231e6b1648c75cc3a3534918f4989246387638918b9d8a2462f4e2a109848c5e9c4123169b05634fc46158e2f1199908dc462d3627118f708ec463fc235e09588c734c29a53311853988c466a2231609e88c7c2c5a2324611a88c59cc4a2316831c88c7a0c7c8129118f2e8c446137a21118bde85a4a7c231fa50ebc4b846414239e09b08c57744c231e351d08cbc842cd52a118f148c84629a622118f848f0462aca0ae89608c2004682334010ba4490463ae615729c08c20045023146115104c046148616229008c72e47f013fe18a3c8bf861336147a9bf0c20044fc308811df0c7e5c73c12be18e5c85de267c30a590e1c48f86133616c69ef0c266c3ef52de18b4d8d7861536094092f0c787416d139e19f708a7863d0631e19d7088786514216529f70c508c5dc30a231b70c5a0c4dc31db30b294eb863d062da09570c788c65c308571170c73dc79c309cf1670c567c69c30bff1270c918471c331611470cad8461c30bf31070c502c7ec3167317b0c7dcc6ec30a6b13b0c246c76c31deb1dd04ad86100233618ba488d8644c23d618f408b5863ea235618a30895861262396198d08a5863bd21dc898b0c29cc42c315731f30c5dcc5cc316731b30c75cc4cc31f731d30c5bac54c31d1b1930c55ac774122618ba48f18612c22c619f508d18663421dc89230c7c2c70c3148b1430c2a2c60c316731030c75cc7f431f7317d0c5bac6f431e6b13d0c5c6c774320a115d0c594c67431db311d0ca2847b430a2316d0c7d0c2bb935a1840c8968638321e289cd0cb2842d2529a19c5085d22634309e910d0c234412613ea18ef48ba862d2215309b50c2f6c4d431fdb1d50c5a6c55431d9b1950c5e9c45431ec71e50cb80414b92ca18f2e8d2863e0624a18e8182cf271431c530ee44a2863b6630a184218588a414315b31f90c230c14452f2184b9870aa6e431d491390c2d24764314891590c53c4128133218f2e88c86158e3d218f638b4862d3635218ecd89486153639218ee38a4863fb6312184dd88486167a3e2185a48b8863a0636219010822e24c4309611d10c25543b692a2184b087a02644316730ad54888610023c218a1a8b0863d9a34218510856d24843169b0e1d4e0863d0228218ab58c0863ee617729010c79747f830bd917e0c7bf46f83094113e0c2f0429713bc18a21823d257830b03045c4cf062d3623c18ecd8f70615362dc18fed8d706128225c18a44875227383086714e0cb804458131c18fed8870613763ec193608bb06169236c185e0874e24d83159b1d60c7f6c558309411960c22243a9122c18a6d8f3062c762cc18f638d306156224c18e588e30614ba28c18b2e8c30629d220c18ed4878a27e8308a517a0c5a646e83278113a0c766c7683163b15a0c5eec66831c7b11a0c2fec7a83086716a0c2ae46a832e0112a0c2ee472831c9514a0c714462830a650f14485062d360a9a9f20c5bac28452e4185de874e26c83159b1320c7f6c74831d491520c2d24648308891120c23c412813c418b5d8b1062b7634418b4d891062f3638418e1d8a106107630418f14881062e121d489fc0c7fe42af12f818fd28de0611861f7893c0c79747703159b15c0c26ec67031d7b11c0c23ec7b0317c716c0c74e46b0314b912c0c7bf473030b3d14c0c56f46303158510c0c5a147d0308f11740c5c146d0315d904a049a063cba3a818acc8aa063b323281859e88a063b8e3c818be38b2063f8e34818b4d892063b363881842d8a2063eb630818b1d882063f363f018e588bc063c5237018b68825024e031e931d80c58ec56030b3b1980c2fec460308671e80cb8045a031c951a80c79944a0309651c80c78a4520314d31880c7144420317711f00c7fb42f512e01920087a4a6c031f311300c53e417713a018acd8a8063af63201847d8880612823c018b828b00611e20a849a00ca0043d0124018fd98e00628e614d29400c55cc60031d731000c522c3b91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0b1d9cc246c567332a9199cc594c467308491e9cc742c5a73170b1a9cc75cc4a731f731c9cc27ac52731e1b189cc208c42731e3304494f8e612162e398b758d8e62836263984248e8e610462a3984498c8e6655222398f198f0e615162c398b298d0e63ee6171a921cce364707321d9141ccef6460731673101cc58ac7fb316eb17ecc506c6fb309b513ecce56410453bd98ba48af663e1633d98a1588f6665523dd98ee48b7662cd235d98bf889766102a39d985e58a7663ae631d984958eea243b315e91f6cc51c45db314491b6cc242c4db31d0b1d6cc59cc55b31d73196cc246c45b30bcb1e6cc27ac59b316531a6cc205449b30b3304114e3662e9228d98b728c36656b220d98b948fd6611522f598a248dd663d8227598a858ed6612e614f295acc816466b3082311acc99647ab3167316acc58ac6ab3141b12acc26d472b3089314acc2b3462b31e3310acc78d47cb31653172cc70ac6cb309730a8d499662e923a598f858a966285632598a75889663b923c598a618b1662fe234598f19891663c6a385984498a166136a305996c48586a40b31eeb1fccc25cc5f3316cb0f924de66100227998ba48ee662bba2b9985358ce663cd623998ab58f6662ce62d998eb98d6663ee6259984858e6662b9629998fe58c6662c56219985f58fa6628362e998a458da662ee626998a498ea6665522a9993648ca66109222998a248f26657522c998ee48d2662cd224998ef88e266102a28998f408c2663da6209985388268a7e333a69178cc96a46e3332c91a8c49c662caa3b198e4c87af256331fa5198cc230c723123198a688af827a333781168cc5d8c39b13519858b8efa24a331ea30eb84e4662ef229198aa58c4663a9621198b398f86612e62e198b758d866283626198b358e86610462a198a498c8663e7a15dc910cc7cf478330aa3160ccc0642ca534198b28890663eb60ab09c0cc29443c5128198e41852e260331fa5100cc230c7fd3082317f4c5de46fd316eb13f4c59cc2a953be98fdb8afa6100233e98ba488fa665523de993648b7a6109235e98a24897a66ad239e98b398a7a6285631e98535887a612363ee98aee8bba649d236e98e0d89ba614363ae98b0d8aba612e632e98eb988ba616e63ce9844d8b3a6179634e98a958c1a249d308011c74c224c51d314931874c7cf441d31cbd1fb4c2a8c5ed316531bb4c230c4ed30b631db4c208c56d309eb19b4c75cc46d3092b1eb4c26d45ad317210f1a4d5a62e92256985658e5a62b9629698a0d8c5a64c5221698a498f9a63e922e698bd28d9a6102a26698f6987c9274d31f0b1534c522c64d30a8b1134c59cc78d31d731634c7dcc68d316eb1234c506c70d31e6b1434c5c6c7e9130699c94881a63b923fa98bf88bea63be237a98f4089ea62d823ba98f1a826d25753080119d4c51c447531c711ed4c7a045b5314d51ad4c5c84136925a995948e6a63e8629a984858c6a63a1621a98b858faa62ce62ea98eb98daa63ee626a9848d8eaa613d62aa98f0d8fca2655317491154c57a479531ee90ee44b2a63e1634a98545892a62ce638a98fb98a2a62dd630a98a0d882a62e363f2984118bca6112637298a4989ca63ac63b2985698594a5653090b1994ce0244653170b1e94ccd245a531f731a94c7cf44a531e1b0a494e4a62e9229298b948c4a63e522129840a8f8a63f4a2e298b298d8a6154623309314c20047453090b1514c572c64531fcb1114c58ac7853141b1614c224c685314931214cdf2470531d731414c28ac60531e6b1014c57747f931cbd17e4ce124136937c9840089f262e923bc98a458af263a3633c98ee488f262bd23dc98a248b7262e5235c98a388972638e239c9840a8a7263d0231c98fd2887262e423ec98b298bb26136a36c98551853524d9308011d64c7184559315610f404cb2614e622c98ab98f3262ee62cc98b398d3263ae624c98fb98e3262dd628c98a0d8c3263a3620c98ab58fd2629262f498aee8dd263e7a274985518ed2610462b4984618594a6693090b11a4c742c7a93170b16a4c59cc6a931d7312a4c7dcc72930a6b14a4c246c629309eb10a4c786c7c9315dd1724c208c6c9314931324c230c74930aa30b294a926291632498eb9879aa449316731e24c75cc58930a6b1a24c246c489309eb17084e1262e4228498566878d260931e5d1024c7ef475113f8984008be263f4237898b3087a024f130be91dc4c243457130b6119c4c212447131db51ec4c2c2c5b130b730a954d626295a25898eda8e6262c5629898a958c6262ce6218985b98fa2614d62e898b0d8da262bba26898f518524a7513147d05194aa261282328984d085be245131d391e44c5ae42df12c898b5182f4a69131f730a0549226128638898fcc87ee251131e5d1844c52e441131efd0e9c4fc2638e21dc89784c24346e130b611384c8fc4761326f10eda4ac263ff2330986028755a46131d73050d4f426121a24e09684c29ac2bb935098f2e8942642123909859e8a42613b231098f4c874e242131e5d1f04c77545c130b991b04c7fd44c1309bd0a5c4e8262db21d389504c2fcc6413140b1104c59cc78131f731604c29ac6813091b1204c77ac5c2138098aee8a0262ce60a6a9804c208c401329b1050d4ffc63ec615dc97f8c5a8c292537f185f489fc616c23bf191f88afc673e2144899f8c59542bb923f185f48f7c616c22df18486824c26be30bf712f8c538c121d39f19d788742a53e30aad18f8c5d8443e308931f78c28e45de31c4b1b78c2dcc2c3526f184958ebc63ae61ff29578cd3c4383532f1848687b5a45e316730a0d4f3c628362cf18b398232a69e3097304d5493c615fa1f449c78c736c51e33d311878c5e6c41e30bed1fb8c271c2cb92f718ecd8ddc62c761e2893b8c766c3fb53b718f498adc6153633718acd88dc62d363d718ecd8b5c6158e35718433895c67ba229d09cb8c797452e30afd18b8c73f43d6521718e50872c27ce31e931738c70ec6ce3093b1338c5a6c74e3085b1538c57ec64e30ac71138c719c78e3) (ReplayFast.packedGroup 6 0xb0b1feac54c45fab14491beac2ca44fab08c10bc84ef563d462bd58a498cf5655e20b8c91eaca7447bab1d9b16eac566c6bab094112eac514473ab0ab114eac7d6c63ab1cdb10eac5a6c7dab179b176ac5e9c6dab09c710e849b563b361f869d6ac52142e892ad58acd8250265ab1ff11e6a48b5639c608929e6ac202439c52cd584008d35629c624d585668e356109228d58fc48c35611ca20d585608fd5673623f8097aac20046eab1c3513aac5c8476ab15dd15aac212466ab0a6b11aac59cc12153d558f058b5562a1635558f15895563836395584248a556136a3155844988556159a1d089f2ac54843af12e558af98d9562a96265585358e9562bba2a559d708c9562ef222558ebc8f1562eb214d0962ac577468ab3ae1122ac23f43af138558fd28a156118630558411881562dd63f958af58be562ce6379585b989e563e163b958be58ae566552081499cac592c472b094b1ecac59cc5b2b0b731acac5bac4b2b0b1b1da44e6563da629958a498c656397221958a0d8fa562ce6164a974ac78a46d2b1c95134accf4438753a958b398aa562c961cb8994ac75d417e922958f858f25615162c958b398d2563ee624958b758e256283628958b8d8c256104620958a498fc5611862f158f698594a6e2b1d9b0acd49c56165214489d8acb80439292b158b278c852662b08e5118ac7ba47a2b32a9168ac222c6a2b0973128ac77cc722b1d4b148ac53447f01311584f9884563d163e158ec882aa25c2b17491b0ac5e944c2b0b651d0ac7724542b1f2905e94c856100222158ba48f0563ffe2c159d028d05649ca241585888e0562e22281584f38c0563d2e20158fcb8ff967e322fe58fa18df962c3227e595f28ef962a0a3ee495f2c224c67cb149311f2c7df47bcb1d6316f2c2de46bcb154b12f2c752c73cb167314f2c25cc63cb3f0510f2c546c76513ee5850d8bb963ae636e584f589b9610463ae58fc18ab962ca232e58ef388b9615623ce584528b3962d3234e59ff08236a49cb08011c72c5d2451cb31a51872c718441cb3da51fb2cbbe45ecb2fa51bb2c9b244ecb1eb11db2c26c456cb1cc919b2c54dc46cb25a91eb2c7d0c5acb17891ab2c23944acb2e651cb2c506c52cb167318b2c57cc42cb164b1f32c552c46312e6584498d996292626658fbe8e9963ac62a6596328c9962ce622658af98f1962a963fa49632cfc1468cb0ad31232c594c70cb151b1432c25cc60cb1df31032c752c7f4b14d10fbc4be9614e637a58ab989e962ce63ba58eb98ae96283633a59f8288e963a362f289ed2c248c5b4b14f71ad2c524c4b4b26c91cd2c506c534b167305394c696464a21a59d528fa965df22ea584918da9629ee26a598528524a754b08011552c5d24654b08dd1152c9294794b1eb11652c54dc694b25a90fc449296764a38a58abe8a296112630a58a0d882963c363f258b398bc963ee637258f8589c962e1633249d92cb2a4564b29a91992ccaa41091232584008f4962e922d2584d88d496598a2525977c8e4967c8a292584ae8c496604a21258b398f89612162e258fe58d8962c5626258a0d8e89611262a258a498c8962afa22258bbe8f09659522c2584da8d096655224258a248e0962d8228258ec685352604b0a731012c7c2c7f8b091b17e2c526c6f8b32a913e2ce614778b29a915e2c5124678b2f2911e2c5d247b8b1c1b16e2c286c6b8b161b12e2c25cc738b1d7314e2c2dcc638b082b10e2c2f2c7d8b152b1762caea46d8b1dc91362c59a4758b1e691562c2054658b15d31162c594c798b1d630b994b316100234c58491893163aba38c5846e8a316292630c58a0d8831638363f458b0d8bd163c3637458b3989d1612e63b4585b98ad163ee63345853988d163e163d458a158b516105635458a95895162e16394599548a5162892314595d4885167f5229a09f22c5d245c8b2ef91b22c25744c8b3b051d22cfc14548b16731922c29cc448b1f0b1e22ccaa4588b39851a22c208c488b29a91c22c7bac508b09eb1822c57ac408b14491fc2c25cc5f0b1d731bc2c2dcc4f0b082b1dc2c24ac570b0a1b19c2c5f2c470b2ba91ec2c524c5b0b1dc91ac2c7b4c4b0b1669040a4e616100229858ba48c6163afa21858abe8fa1611262e858e0d8da162c3626858f0d8ea1612e62a8585b98ca163ee6228584158f2162a562c858b858d216136a24858a248e2162d82288595d48c2163d0220858ef8877227e0b16eb1782c506c6e0b08231382c55f411253b059c828ac16104633058abe88c162e863d0584498b4162ca635058a0d894162ce6091a9c82c5bac520b09eb1882c59cc420b1d731f02c246c5c0b0a1b1b02c594c4c0b1d6304494e8162e922a058b418c8163d06220584c18f0162b2e2c0585bb8d0162aba24058b978e016104628058b758c0163dd6200584f58ffe62ce62ff984b98dfe63ae627f985398efe63e162bf98aa58cfe6105623f98e858f7e612562df993648d7e6655225f984248e7e6289229f995d48c7e63b9221f98b348fbe614d21778977ccfc646df309e7137cc54dc75f33799157ccfee465f31493117cc506c79f30a1b167cc586c69f31e1b127cc59cc71f31d73147cc2dcc61f31f73107cc29cc7ef31f0b17bcc50ac6ef314eb13bcc2f2c76f309eb15bcc54ac66f3170b11bcc9b247af332a916bcc21246af3144912bcca5e472f322790a614a5e6100231798ba4885e610463e79845e8b9e6136a36798b90899e63c6a3a798f408a9e62fe232798a388772244f308011e3cc5d2458f30b331a3cc205448f317291c3cc772450f31df1183cc7a0440f316c1132c4fee610022fb985518dee63e7a27b98e5e8eee6157a2bb9955c8cee64d9223b9979c8f6e641722db98f408d6e62e4225b984da8e6e62c5629b984958c6e62a5621b98b398fae63ae62eb985b98dae6123626b984f58eae62c3638b8955cc29cc65731573115cc59cc79731d73165cc5bac6973141b125cc746c71730823145cc224c61731e330b29482e610023f398600890e25e733e391b9cc59cc4e73))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e81116ec29cc79bb1e73166ec59cc69bb0973126ec702c71bb162b146ec506c61bb1c2b106ec26d47ebb089317aec524c6ebb1e3513aec7a8c76bb14e315aec75c466bb15e91eaa48d7628e23d5d8f0f8b5762e92355d9d34877224abb17491caec5b2452bb3a6918aeccb2442bb2b2915f44f9762c1a2e5d8a218d4726cbb0801132ec5d2474bb321d152ec7a0464bb345d112ec5b2478bb1ee9162ecaca42891345d8ba4891767d3a385d8a0d8a1762c36305d8f0d881762ce63f9d85b98be763ee6379d8af989e763f163b9d8aa58ae762856339d8a9588e762e163d9d8eda8b6762892359d8fc489676121a399d8b728a6762bd2319d900e886762c4a3bd89f4ec524c5d3b0aa31b4ec7cf44d3b0abd1d4ecd474553b090d194ec5834453b2b1d1e4ec242c593b1d0b1a4ec59cc493b1d731c4ec246c513b09eb184ec208c413b08c31f8ec594c5e3b17491b8ec28944e3b16251d8ec532457d92b1d8a248cc763f12231d84728f4762dca2d1d8af48e4726a3b1db5128eceec42c45391d8ba48a4767c3a311d8b128847674d22be89f0ece8745c3b16731b0ecef644c3b085315f64e87611e62a1d8f798f3b2643b0a73110ec79cc783b1673160ec25cc683b090b120ec58ac703b141b140ec70ac603b2b2d0fc4480763c363fed9fb68bfb63ee637ed847289fb62e1614489df6c25cc11552bed84008cfb614e623ed8af98f7b63f162ded8aa58d7b6285625ed8ff58e7b63d0229ed9fb68c7b6112621ed8a498fbb6157a2eed96768dbb669da26ed8fc48ebb62a162aed84b98cbb629e622ed84f98f3b617221ec09676c53442af134ed8bc2893b639c638ed8e6c8a3b6159a30ed851c883b6746209b49fb6c586c5edb1e1b1bb6c2dcc4edb1f731db6c712c56db152b19b6c5c2c46db09b51eb6c7e245adb14d11ab6c78d44adb3f811cb6cb35452db140918b6c736442db149914f84f9b610022e6d8ba48d9b63ffe266d99648e9b674d22a6d95948c9b657d2226d8a888f1b616222c6d8b888d1b62dce246d840b8e1b6152e286d8f4b8c1b63b2e206d842b8feb614022fad8a808deb6119227ad958c8eeb62c322bad91968ceb6289223ad8fc48f6b62dca2dad98568d6b6443225ad8b298e6b6292629ad84218c6b6283621ad8e0d8fab62c362ead8b398dab612e626ad85b98eab628562aad84d58cab610d622ad844d8f2b62a562cad85e98d2b6136a24ad85768e2b63c6a28ad8a6682132615b091b1056c546c7e5b16731796c25cc6e5b162b1396c506c765b1c2b1596c26d4665b2849044948cb610e23d2d94968b4b62ce6352d8e05894b62836392d928c8524a525b154b1896c50ac425b091b1f16c88645c5b16531b16c524c4c5b1cd31d16c210c545b1c1b1916c286c445b161b1e16c25cc585b1d731a16c2dcc485b0a0b1c16c5e2c505b1d6b1816c226c405b0bcb1fe6c27ac5f9b1c4b1be6c54ac4f9b1ebd1de6c208c579b09b519e6c2264479b1e351ee6c7d345b9b1d711ae6c26344b9b1de71ce6cbd34539b08e518e6c5b94439b3f811f66c2f4c5d9b0b6d1b66c72644d9b09051d66c5944559b08a51966c7164459b17e71e66c7b14599b33511a66c598c499b14a71c66c729c519b099b1866c766c419b1e471fa6c59b453a12f4d84248dd36299a274d938c8ed3677aa2b4d8e1c8cd363ba6234d8b3c820527a9b08c316a6ceb846a9b3c910b29495362a96394d85358a53675c2177898a6c7ffc429b2ab51f26c59cc5c9b160b1b26c552c4c9b15ab1d26c51ac549b0a6b1926c5774449b3ae11e26caf94589b0b791a26c5de4489b1c1b1c26c23f4509b1f7d1826c2d64409b1fa51fc6c23945f1b09731bc6c21244f1b082b1dc6c7424571b14d519c6c5634471b151d0b664f6362ce616ea96c6c506c6b1b1e1b12c6c59cc731b1f7314c6c7c2c631b170b1c464863612e6082a9f46c20045d1b17491b46c72044d1b1eb11d46c26c4551b09c91946c2ddc451b14f71a524f2362ce62c8d8f858caa2691b2ca91246ca6a4711b32a90a244a2362836308d850d882362ce63f0d8eb98bc363e16370d981289c3613d63b0d9cc28208a561b08011986c2fa4461b090d1e86c2d845a1b36351a86c5a544a1b20751c86cbfd4521b09e71886c523c421b172f1f06c22bc5c1b1fcf1b06c54dc4c1b37991d06cbe94541b3aa51906ce034441b1e811e06cbd54581b09211a06c56d4481b26f111f84e0361002280d8b608c0363982200d8a248ffd673e2153097fac20046feb174913fac87d477eb34f515fac2c4467eb171111fac57247beb159716fac7e5c6beb269112fac9ed473eb1ff314fac7d0c63eb230915f2487d610023ef586008bbd63ea236f591f889bd66fe23af58bf98abd63fe632f584b988bd63ae63cf584158b3d6143622b49a7acd9d449eb08931c7ac524c51eb1523187acc5d441eb14491fbac242c5eeb1d0b1bbac59cc4eeb1d731dbac29ac56eb091b19bac27ac46eb0a231ebac588c5aeb20a11abac7a0c4aeb3ae11cbac2b4c52eb098f0b294c5d6100221758ba48f9d63d622e758b6089ad26ceb0801133ac5d2474eb0a1b153ac786c64eb1d73113ac7dcc78eb1ff3163ac5c2c68eb1531123ac212470eb1449143ac730460eb09b1135a481d6397a3fb5845e8bed6292637b590048588a4f6b08011ddac5d24576b088119dac2c44476b17111edac57245b6b15971adac9a444b6b2b191cdac2fcc536b140b18dac59cc436b1f731f5ac29ac5d6b091b1b5ac77ac6fc126b5965a8ead62ce62ab58fe58cad6283622b58a6a8f2d63b1a1492965ac2004696b1749125ac29cc716b1f0b145ac7a04616b098f105acb4d47e6b1493179ac76346e6b14d5139ac20ac766b0973159ac5fcc666b31a1119ac54c47a6b0b290ee44b4d62e9235358e0d894d61436393584b98a4d63ae631358415884d63fe63e358a6a8b8d663423f089b1ac20044c6b17491d1acbc24546b1db5191ac2c44446b1e2b1e1ac24ac586b152b1a1ac25cc486b1d731c1ac2dcc506b09f3181ac7fcc406b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26531b29ca04c552926539cca8e94e672a1cb89529c914c64a715d31129c72e478a7164b1629c59cc68a70acb0f924914e674638539d4a8ee4a50a72f131829cb64c40a733a31fc9cee4c5f2716731bc9cff8c4f27084316494ee4e2b962b938a0d8ce4e102a23938a498f64e3f4a3b2896c9c20046b2715d312c9cb24c7327167314c9c2fac6327141b10c9c524c7d271f3d1749c268c6d273d4d1349c29c475273c931549cbe9465272be51149c24843d013c939b718ec8a592717491a49c7c2c4927091b1c49cff8c51271dc91849c594c4127095d1f89c29a456312f1384008dc4e2e92271391098ec4e452a2b138ee48cc4e3be2231385348f44e17e22d138bf88d44e603225139b098e44e2ce6291385398c44e7fc621138f408f84e12ba2e138b608b40a6c27141b1309cfc14742708931509c524c64271ed31dfe4884e67463c139c2a8b04e2ca6341391f18904e154638139ff18a04e2ce630138ae58804e7e0a22fc9ff1c5d245fc71f0b1bf1c552c4fc70a6b1df1c772457c73ae119f1c5e947df123e38a498f78e28362de38e0d8d78e143625e38b398e78e12e629e38eb98c78e3e1621e3844d8fb8e17962ee3970a820526dc708011371c2c0475c717011571c9d8c65c716831171c7a0c79c71f931671c208c69c716eb1271c27ac71c716731471c75cc61c71feb1071c742c7ec70a1b17b1c21246ec732d5044949d8e10023b638aee8ad8e4b523363853588d8e2cd63d6384248b58e2ce6356384b98958e1642396384048a58e3fe2316384908858e28363e638ea58b98e1036366397c088b524cc714931d31c506c54c71c1b1931c59cc44c709731e31c246c58c7089b1a31c2f4c2ca524638b278a68a70c715851431c5dec60c71f7b1031c5a6c7f47099b17d1c70ec6f4717a713d1c77ec774735a11d8a4ae8e146614d299d1c5d244747091b1ed1c5c6c5b4716731ad1c7dcc4b4715cb1cd1c2a2c724529a384008c68e2e9221a393918fa8e29022ea385888da8e2e2226a38acb8ea8e11922aa38aee8ca8e4b5222a3958c8f28e14d62ca38f358d28e289224a38b398e28e3ae628a38e058c28e283620a38e8d8fc8e29262f238b298dc8e2d461d709391c717c764708011591c7a0466470a731191ccb247a4716731691c5a0c6a471e831291c5bac104539238ee48a48e2f4a08149891c774c42470b8d0eb84f88e12162e2385f58d88e289226238e388268a744708011511ccc443d01322384ae8888e2aba3c238eae8b08e16ba34238bae8908e2e7a38239f468a08e5652302399648808e10923fc38a248bf0e7f0637c39a6189f0e10023bc38ba48af0e2a0233c3840488f0e3fe23dc39c418b70e2e5235c395618970e292639c38a0d8a70e383631c3850d8870e2ce63ec384b98bb0e3ae636c3848d89b0e11363ac385e58e4a255870aa31961c7cf445872f7d1e61ce15459873bfd04494d30e100224c38ba48e30e3d0228c391ee8c30e59fa20c38e888fd0e16222f438b888dd0e3e22274384648ed0e10622b43958c8cd0e728623438f518f50e44322d438eb88d50e123625438b398702a72871fff14a1c524c6287141b10a1c706c7c870a1b1721c59cc6c8709731321c75cc74870a6b1521c246c64870a0b1121c22ac788714ab1621c27ac688739e11221c594c708708431421c5434608716f51021c5db43ae13f8384008be0e2e9237838fff89e0e397a3b83903a8ae0e292633838a0d88e0e38363d83850d8b60e2ce6358384b98960e3ae63983848d8a60e14163183844d8860e3fe63e8385e58ba0e295636839c9489a0e71063a838f408aa0e3a223283858888a0e14623c8392418b20e2a1a34838b2a875c2490715550eb84e20e100228838a808c20e3be22d5c9041c766c7e07163b1ad04bc0e1336145a9b81c2a6c4e07159b1d81c5a6c56071d9b1981c2b1c460708671e504f40e4a0a16529681c5d246a073dfd1281cd3f472070aa31481c2af462072b291081cbce47c072f7d1701c51246c0708931301c51c474072d5d1501c5e9464070a691101c2fc4780717f11601ceff4680708c31201c208c700716eb1401c27ac600716731001c75cc7ffb1f8b17fec552c6ffb144b13fec28e47a313bfd8b298aff639c633fd8a8d88ff612e6081a9efec7cf45bfb08431afec524c4bfb1c1b1cfec286c53fb1e1b18fec25cc43fb1d731f7ec7dcc5dfb16cb1b7ec2f2c4dfb170b1d7ec512455fb1471197ec7c9445fb08151e7ec5e945ab92cfd971e8fdf269fb0801127ec524c71fb237d147ec786c61fb0ac1107ec7dcc4fd93f7d92be87b5a5efb141b1bbec286c4efb16731dbec75cc56fb091b19bec27ac6e91237d8a498f5f63d7a2d7d8e0d8d5f612e61d6a92bec200472fb174914bec7ffc62fb0be910bec92f47cfb1c25173ec28946cfb089f133ec532474fb0b93153ec507c64fb0815113ec572c78fb1dcb163ec2f2c68fb1673123ec25cc70fb1d73143ec29cc60fb0b2b103ec22ac7f7b086b17dec742c6f7b0a1b13dec7a04777b157515dec5124677b149311dec29c47b7b087116dec23046b7b1ca312dec7cf4737b0aaf14dec547c637b16ed10dec5eb47d7b16f5175ec77146d7b0a1f135ec2294757b1699155ec7354657b09ed115ec5614797b174d165ec53ec697b085b0423492f6100238bd8ba48a2f6565230bd9964882f610923f3d8a248bcf63d02373d846089cf628e23b3d96ae8acf614d2333d851888cf617e63d3d8ff98b4f62816353d8b39894f63ae6393d8fb98a4f61236313d850d884f63bd63e3d9ba48524a5c7b08011b1ec5d244c7b1d111d1ec2c44547b1711191ec5724447b0b671e1ec2fa4587b0a311a1ec2fcc487b1ff31c1ec59cc507b1d73181ec246c407b0a1b1feec886429252fdd8fb9877aa6fbb34890ef549f763ffe09be9deec7ffc57bb091719eec7c343d2d23dd8ba48f7763ffe2ddd8a5a8d7767cba25dd95868e7766dba29dd8ae48c77616ce21dd8f4b8fb763a2e2edd95a88f9b26dbb365d136ec957475bb235d156ec200465bb) (ReplayFast.packedGroup 6 0x349b8ab08926e38c2389b93648a26e5f4a3b22984dcc02c385d209b8f498fc6e38762f1b849d8dc6e2d36271b842d8ec6e2bf62b1b85638cc6e38ce231b8e4a8f46e14ba2d1b8e528d46e3a3a14d2928dc7a4c72371693148dc2a4c62371fd3108dc52cc29a53e1b8f498b86e3962361b85748986e39b63a1b8b8e8a86e2f36321b8a698886e2ff63c1b8e5287252583716990a5c4d06e3ae6241b850d8224a70370b49140dc9dc47381301b8f5f8806e57d608ee9ff5c216c3f8d2feb854d8dfae387627eb84a08efae3f221e2895f5c571467d717bf16f548fae15363deb8b4d85dea5bd7091f10f54d7ae3d3625eb8fbd8e7ae128229eb8ae08c7ae13820a8490f5c92ac7dd708891775cc3ac6dd71dbf1375c2ebc75d715051575c576465d70ab11175c86ac79d714db1675c5b4469d71d9b1275cfeac71d71fdb1475c5dc43c9130eb8edf883ae72d63f6b844a8bdae5c02376b8bd389dae2d363b6b8fad8adae17b6336b8e5888dae3c923d6b8b508b5ae2da2356b8b54895ae7f560bae9cb5c2ebc52d7150518b5c576442d721ab1f35c5b445cd73fab1b35c5aa44cd71da91d35c56a454d71e491935c2f6c44d71fdb1e35c5a6c58d71d9b1a35c7d1c48d70bfb1c35c7b1c50d71c951835c717440d71665044e4feae3cba2fab8f148deae387627ab851d8eeae2d362bab84cd8ceae17b623ab8b5d8f6ae15f62dab8f248d6ae3a7225ab845c8e6ae290a29ab93408c6ae15fa174490d5c79747d571cb11755c7d6c6d5714db1355c5a6c75571d9b1555c296c65570a071155c26ec79570ba11655c22e4695716fd0b9a492ae7e560bae9c55c7254515716650a694c2ae3d4615dc9055c7fb429a53f2b8a828bcae5c56372b8ecd89cae29b63b2b8b1d8acae17f6332b843388cae39623d2b8edf8b4ae5c02352b9f15894ae3c5e392b84e88a4ae38ca312b8f14884ae294a1c949f15c71e47e812e2b8f2e8d8ae3d86262b8acd8e8ae3fb62a2b84dd8c8ae11f6222b85138f0ae12822c2b8acc8d0ae11e2242b8a5c8e0ae5112282b8e9c8c0ae3c92202b8e418ff2e3c8a2fcb8ade826126f971e9313e5c79b47797096d15e5c2d7c67970aef11e5c21bc7b97085d16e5c57146b9723d11b204972e3b3639cb8a6d82ac253971c6d18e5c21b42fbd21cb8f0687b5a7d9717491765c77a46d9709e90ee449b2e15a63acb8b518ab2e2c4632cb8bef88b2e121a09d69e65c287c59971ddf1a65c5b5c4997090d15b04e32e619628cb8edf8852a61971e931065c79b47e971d6d17a5c5a5c6e97097713a5c2d7c7697150f15a5c2cfc66970aef11a5c25fc7a97086f16a5c2fd46a971ec512a5c2eb472971c1114a5c2a1c62971d9b1b204852e2e2e3e4b8bdf8fe2a5c9717c518a84d92e17b6264b8b4d873ea74971e5d1525c7464649709371125c7a3c78971d4f1625c5d3c689709f71225c541470971c111425c5f1460970bad1025cf1043a713f8b852f8be2e10ee378b8b5f89e2e2c1e3b8b849f8ae2e175a338b8a8288e2e38223d8b8f498b62e47aa358b99058962e17da14d29cc5cda843a91298b84008c62e7caa177890c5c5a0c7d171e8304114ba2e3d46084c9b45c52641471268b944482cf275171fff1545c224c6517141b1145c59cc79171cab1645c56ac6917146b1245c2a347117151d0ee64a22e1002308b84248822e28923f0b996a8e82a5e171e1b1b85c7dcc2e15270b8ef6878a2761717c7059e4ac2e4f6216229985c242c2891230b8a5c8f42e51122d0b844182cf26a17150d1285c75cc2955390b8fb18a42e1126310b8b668842e6442141a9f05c5e6c138d2e0b8bf68e3c26c1715d91305c76643a713a0b904c87a02541709b50a864c82e2f4e220b84338f02e2d362c0b8ecd8d02e3eb6240b8acd8e02e1562280b8a2882502601727b31005c2fa47fe708e517f9c7ba46fe7307313f9c2c5c47e53bf38b2e8afce612214d299f9c2c0c167923f399548f7ce3e162df384458d7ce291625f38e458e7ce151629f38b398c7ce12e621f38eb98fbce16e62ef38fb98dbce2dd626f38a0d8ebce3be62af38ea58cbce3cd622f384a58f3ce2e362cf384498d3ce292624f394798e3ce2aba37489479c200461e723731079c5a0c7ee70ad317b9c594c6ee71d6313b9c230c76e715dd15b9c5c0446313373858e878a246e708231eb9c717c75c12d738f498d5ce14ca25738b328e5ce3c5229738a698c5ce12762173842d8719a7ce7169b0bd34b9ce39f63673857d899ce2df63a738b4d8a9ce133632738ecd889ce2ef63c738fd38b1ce53a234738ac2891ce5c0238738ef68a1ce122a3eb09839c200440e709191fd9c54645f670ae71bd9c2c04662927b384008eece5b662bb38f008cece160223b38bae8f6ce39ba246296d9ceb4c6b67333312d9c92cc73672cd314d9c7a0c6367098310d9c55747d671f5d1759c208c6d673c931359c5bac756709eb1559c59cc65671d731159c742c796708491659c5124696714711ff1492ce100238b38ba48a2ce162230b38b88882ce2b2e3f3385008bcce2a023733991189cce48c63b338fa18acce60122be49999c2004466717491e99c7ffc5a6716831a99c96a44a672cd31c99c512452671d111899c2c44426717111f19c7a5c5c670a011b19c54044c670ac91d19cc88c546724631919c7d0c44672be51e19c506c58670a1b1a19c586c486716731c19c75cc50670b731819c552c4067091b1fe9c95345fa71ff31be9c27ac4fa7152b1de9c2de457a71fa519e9c28c447a70a231ee9c23f45ba716531ae9c2d9c4ba70a0d1ce9c710c53a7161918e9c541443a71d171f69cfb945da716111b69c245c4da7314d04da4eb4e10022ad384808cb4e2e0222d385ae8f34e29ba29a29669c200469a725a91269c212471a714491469c854c61a714711069cc88c7ea73c9317a9c7d0c6ea72fa513a9c7a0476a70b2115a9c248466a7255311a9ce54c7aa7141b16a9c524c6aa70ad31f114954e7e0a39538b398a54e2a963153954a82de242a728531f29ca94c5ca7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15031af3c7f1c167925e78b5482ac273cf08d50b7a4a79e14c21e8098f3c29cc43cf167305794fb9e2a462ee78591821126dcf16090ee449b9e13521e289d73c946c14b92ae7854d8cb9e2b3622e79b818f39e2d362ce78ecd8d39e134e24e784338e39e4a3629d09473c241461cf0a050eab4839e10023f678ff88bd9e17e237678f4089d9e58223b6785398ad9e2bd2206699b3c29cc46cf15731eb3c59cc5acf1d731ab3c242c4acf148b19924e59e1696296784658c59e3a0a1f8490b3c75643d013e6784008b99e2cd6366784b58999e2ad63a6784b98a99e16e632678fb98899e29963c678fa58b19e2ee634678f408919e3a0a38678ff887e1250cf0a6b1833c929c40cf16731fd3c71c466152fa78f2e8de9e28da27a78b2e8ee9e14ba2ba7928d8ce9e2a0623a78b8182cf27b4f36a70e1c4b69e100235a78ba48969e180239a78a608a69e15b231a785188869e11fa3ea78fbe8ba9e2ad21dcc9b53c20044d4f16591d53ccf84554f15dd1953cda2c3d0122a7848682f7a794f08491653c5124694f17f111bd4929e2e9238a785358a29e3cd630a78b398829e3ae63f2784858bc9e291632269b93c7dcc4e4f156b0aee4ec9e2d062b278f418708a664f1e550eda48c9e14e23d278f2a8adea5a4f3e871a93c83ec4a4f1db51c93c56d4524f16231893c22f4430d21278e4a8f89e2bf62e278bfd8d89e2d3626278bcd8e89e5fd62a278e6d82ac2644f1dc91113ccaa4784f17f104244b09e2c0a0a2e9a13c2004484f1fff1c13c7a44504f1cc11813c2304404f1eed0a264ff1e10022fc78eda8df1e2b6a27c79cc38ef1e3caa2bc78a1a8e082678f080111e3c5d247b8f0be916e3ced1c6b8f167312e3c2fcc738f1c0b14e3c242c638f162b10e3c5bac7d8f23f11763c54c46d8f1db51363c56d4758f1d211563c7304658f1e811163cb044798f17731663c29a4698f1f731263c2e24718f08491463c55ac618f1d711063c77947e8f398717a3c59546e8f0a2313a3c75f46c213b478ba48ad1e14e633478f8588d1e14d63d47848d8b51e3b923547907d8951e788e39478ff98a51e2816314791438851e3ae63e478fb98b91e125636478ef58991e3b6a3a478ada8a91e14463247845e8891e3afa15dc9e23c2004588f17491a23c8fc4488f15311c23c5d44508f0a691823c7a04408f1cc11fc3c23045f0f1db51bc3cf624171127878f2a87a02770f3d1115c3ccc44670f142311c3cdf7456c13d878a738b61e386e358792708961e6e0e3e869cc3c76d4530f15b518c3c5954430f08350aee4fa1e2c062e878601857726d0f17510ee449a1e28ee3a878f8b8aa1e125e328792708275a450f0bf31e43c502c590f16731a43c7dcc490f091b1c43c77ac7bf528878eba85032610f1e5d1043c74647e0f0b190e9c4bc1e4a0a162a9b83c29ac4e0f1e6b1d83c55ac560f16731983c75cc460f1f731e83c2fcc5a0f148b1a83c5dcc56c125078a698e41e3fda2a069483c5234620f1d9b0f434841e48221d1a9f03c59cc5c0f0bf30a984d81e7b1a1f0a9303c5ea4740f1f9117fd4a81e113a145c9903c7a4c440f0a9b1e03c566c580f169b1a03c766c480f0a671c03c219c574528078bcc82502600f1ded1003c72747ff7168d0e164bfee3d8637fb8bd489fee12a2148c9dfdc250457f708590ac24cfee3be2084891fdc872c127d3dfb907d8588a5bf71d9b04334d7ee3d2625fb94e88e7ee2cba29fb8ecd8c7ee158e21fb9f688fbee2d362efb85d18dbee2f4e14d2937dc27dc75f71771157dc2d2465f738fb117dcf7842fb53cfb905585ea259f709db1a7dc73ec49f716890aa24e3ee3cba28fb8e8c8c3ee3e320a84907dc56cc4dc13f7b8b398526a5ef708b91bbdc5a6c2d75277b8ef887a0276f71c710a244adee3b6a337b9ec48512246f708091ebdc29c458212d7b8b6c85be26af70bb312bdc5b1472f7150514bdcb2ec62f7147310bdc58547cf71515173dc7ecc6cf72e01133dca18c74f717a7153dc7e9c64f71c67113dc5a6c78f7099b163dc216c68f71f5b123dc2b6c70f70907143dc229c60f70afb103dc5a9c7f77093b17ddc72c46f770ab113ddccaec77771c5115ddc78a4677709d111ddc5da47b771c2f16ddc7fe46b773c9b12ddc7e7c73772a9b14ddc56b4637717ad10ddc29d47d7717e3175dc598c6d770af1135dc7d1475771e390ac24aaee15861ef8995dc7ff445771e031e5dc29d43f3d2cbb9d9d8d2ee385e24bb8ffc8e2ee55b628bb8ffe8c2ee3c0620bb8fcf8fcee14ea2f3b8b838dcee10b6273b8edd8b06a76771c65159dc5b646677293b119dc52947a771c95169dc2fec6a771d9b129dc26ec727716990e9c4a4ee4476313b8e4a884ee2bf63e3b8bfd8b8ee2d36363b8bcd898ee38763a3b8e6d8a8ee3c52323b84e8872c244773fdb1e1dc274458771cb11a1dc7d6c487714db1c1dc5a6c50771d9b181dc59ec407709bb11444ff6e3d862fdb8f148df6e6bb627db8e1d8ef6e41362bdb8b4d8cf6e2b5a23db8b5d8f76e284e2ddb8e41822e26bb71e2912edc70ec73b70a3b14edc5a6c63b7099b10edc5aec7db715db176dc2bec6db71d39136dc5a2475b71f050aa24ab6e385e32db9e4d88b6e3f3e3cdb954d8b36e2f5a34db8ad68936e6eb638db922d8a36e387630db851d8836e2d363f5b84cd8bd6e3eb62f9a9badc2f244eb70a651dadc229456b71e9319adc725446b728631eadc77ec5ab717fb1aadc7fec4ab7099b1cadc5e6c52b7085b18adc5b6c42b71d471f2dc736c5cb715c71b2dc2bc44cb71cb11d2dc2ac454b714e9192dc717444b716511e2dc5a6458b71c1d1a2dc7f4c2b09245b8f148e16e294a285b9bcd8c16e2d36205b8fad8fe6e38a20ab097cdc2d6c7535379b8f4989e6e3ab63b9b8fa38ae6e2f4e339b974d88e6e392a3d9b8b328b66e29a6359b8ff68966e7536399b8e6d8a66e2f36319b84e38866e113a1c5c9f4dc29442fe92e9b8bfd8da6e2f36269b8e6d8ea6e3fa21cb0954dce70465371c75114dc766c3a0d3c9b85568b26e6136) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x366f9c47899be6eae3a6f84f78a9be3e5e326f8b84889be14de3c6f84788b1be3c92346f85ed891be2d36386f8b3d8a1be2db21ef89837c7a4c40df29af1fd7c780c5f5f1e3f1bd7c534c4f5f28631dd7c5e9c575f086719d7c5a6c475f1d9b1ed7c2f6c5b5f08a71ad7c75ec4b5f2a8f1b474e6be13b20b3c94d7cfabc635f2f2f10d7cb2bc525d3eaf8f498babe3dbe36af8a6989abe50c63aaf8bd38aabe10ce32af8b4d88abe3b363caf9a9787aba595f1e931a57c3014495f14371c57c534c515f1e991857c219c415f1d9b1f97c9e0416ad2f2f8f498dcbe139e272f85478ecbe29a62b2f94318ccbe2f4e232f84338f4be2d362d2f8ecd8d4be17b6252f84538e4be3af62a8e9497c2004625f2fcf1097c248c7c5f15231717c7e5c6c5f14f71317c20dc745f163f1517c5dfc645f1d131117c2434785f141b1617c586c685f16731217c2dcc705f0a731417c54ac605f1e811017ce0447f9f14350ada4bf3e3d2637cf9c2789f3e29a63bcf94318af3e2f4e33cf8fd388f3e10ce3dcf8b4d8b73e133635cf8ecd8973e17b639cf84538a73e15f631cf8b538873e3af63ecf95478bb3e160a36cf9ba789b3e599e3acf90c58ab3e3afe32cf8f7788b3e13d63ccf91848e23a599f0b371a67c2c5c499f15af1c67c2d5c519f090d1867c5ebc419f1faf1fa7c72bc5e9f308f1c474dd3e3cba274f8b848ed3e168a2b4f8aa28cd3e17fa17e291a7c506c7a9f0a1b16a7c586c6a9f167312a7c75cc729f0b7314a7c29cc629f0a6b10a7c246c7c9f09eb1727c54ac6c9f381116934993e14e63a4f8f858a93e3fe6324f8a958893e3d023c4f9c088b13e7d96344f8ada8913e3a4209309c27c7974509f1e931827c7c8c409f14a31fc7c215c5f1f1cf71bc7c2ffc4f1f1f7f1dc7c78fc571f1e7f19c7c50dc471f090d1ec7cc23c5b1f388f1ac7c77bc4b1f17091cc7c2d14531f1cfb18c7c5a6c431f0bdb1f47c79245d1f08f10f374da3e3c0615ae9347c506c751f2249050d4aa3e11e2328f8f2488a3e2e123c8f8b828b23e7402348f97ab87a12491f08f105e74e23e398a288f8a718224a611f141b1047c586c7e1f16731787c2dcc6e1f0a731387c29ac761f152b1587ce044730d330f8f4988c3e2f7e3d0f92078b43e6c1e350f8a698943e2f4e390f8b4d8a43e3eb6310f85ed8843e39623e0f85588b83e2ed227d69b07c79744c1f1e931d07c560c541f178311074c83e133608da9107cc8dc781f08511607c236c681f2fe1043c4903e3b7e380f8f2e8a03e3d26300f8a698803e50c63ff78bd38bfde10ce37f78b4d89fde3b363bf78fad8afde15b633f785ed88fde114e3df78acd8b7de396235f78b68897de2ed239f78f248a7de13e231f7852f887de12823ef78e8c8bbde3e3236f7841e89bde2cc616849d7bc72c455ef1f5b197bc5a6c45ef0a9b1e7bc5cec59ef09411a7bc2c2415d124f78eba8203271ef09631f684a3de15ae30f78b968575a41ef14ad13434fdde7d622f778ecd8ddde3fb627778ea48edde11d22b778fb48cdde14ba23778e4a8f5de2b8e2d77842d87fea6aef288912bbc52e472ef37b70bdc4a5de2ff631778bcd8736a42ef1f690e4a4f9de3d262e778bdd8d9de38f6267785fd8e9de3d8e2a7784338c9de157222778bdc8f1de392a2c778e748d1de2aca24778e2e8e1de286614d2943bc57d4104130778a718573240ef1e5d1fdbc25d45f6f36b71bdbc26f4167927b78fff8eede3d6a2bb78b158cede125623b78b398f6de3ae62db78b058d6de2b5625b78a358e6de13d629b790508c6de2a3a21b78f668fade2d9a2eb78a71824226d6f1e5d135bc71d4756f16fd04ba4aade2e9232b78f8588ade4eae3cb7846887722596f17df1a5bc74b43fbd24b7945b8b802716f2fa519644a2de2f4e30b78e33882de2d363f37842d8bcde17b637378a9d89cde12763b378f148acde3ca2333785b888cde2f523d3784ce82d225a6f0a9b1a9bc566c4a6f169b1c9bc766c526f0bdb189bc2b1c426f163b1f1bc2d245c6f26e70b2e4d8de177226378bd48e8de2d321ef0951bc21f43a853237842882ac2446f0b491e1bc9dc453a12c378e368d0de169224378ea48e0de14ba28378be08c0de3d1220378416871d27faf09c117ebc2f04177137d784868f61a4faf09c10f244ef5e15362bd78acd8cf5e2d3623d78ecd8f75e3eb62dd78b1d8d75e156225d78e28878a273af098918054a75e3d2631d78acd8875e6e063ed78ecd8bb5e3a3a36d78b1d89b5e10ce3ad794e88ab5e41561e28996bc758445af0a611e6bca26c59af08011a6bc758453cd24d784498e35e283628d78b398c35e169620d784658fd5e3a0a084497abc21642cc537578f01893824eaf164b1dabc552c40212b5784618cd5e2e4a165291abc5d247aaf1c2516abc2ecc102935578a048955e29c6395784248a55e5e16089298abc7dcc3c35215784008f95e10c22e578f3087a026caf0bdb132bc7f6c74af143b152bc5a6c64af1d9b112bc216c78af1dc7162bc5e9c68af1ec7122bc2e9c5f4d385784008a15e2e92305785398815e3e163f979b4387a025f2f09071bcbc741c4f2f0b071dcbc5a6c572f1d9b19cbc5e6c472f1dc71ecbc5e9c5b2f1ec71acbc769c5f4d2597848685e7a732f080114cbc5d24632f3ea110cbc2ca47d2f1e81174bc7fc43b1136978e8d883ea4d2f144f1d4bc520c452d2a97842d8ca5e3f8e2ca0914bc7974792f1d19164bc2c64692f144f124bc7ce4712f146d144bc5aec612f09bb104bc56ec7e2f169b178bc766c6e2f179b138bc5e9c762f1ec7158bca744662f1da71d7348c5e12fa14d89e8bc2fcc5a2f080b1a8bc59cc4a2f0b731c8bc246c522f17cb188bc83ec102921178a618f85e10860822970bc20046c2f3fe7130bc54c4742f1e91150bc7a04642f0a73110bc55cc782f1773160bc59cc682f1d73120bc7dcc702f16eb140bc746c602f156b100bc83ec6b613fe785f98bf9e450e37e78b3989f9e28862d089df3c797457cf1f9b19f3cab9c47cf085b1ef3c5c0c5bcf) (ReplayFast.packedGroup 6 0x1fdb31a0c2504868308f10f245f506392a5d418e528534ada8371412aa053506134275418550877e2aa83149332a0ddc048a830a1b3ca0c588cb2831d7334a0c574c92830bcb040a5c5062e9251418bb29850612d241418a499f906ee025e418e0d9b90614364e418b119d90612e656418eb9999063886464184f99e9063fe65a418bc8878c2d4831cb12520c2ac4e4831ed12920c27444fd562418e589090615627c4185509710613820940b620c594c988308c31f085d106114a54418b4c89e02c883165105585110639b678419f0585972b08308153420cad5c3af1484185d69c10638da5041843698106173a6e00a020c7524ff030b492fc0c2c2444816f818f4993e063ed277818ab295e063a92678185ed91e063fb67b818b4d96e063b366b818bd392e063d8e73818a6994e062bda145cb1c0c294c870315973ec0c2ddcbb03218b36c0c71fc9b0309eb3ac0d1204ab031d7332c0c25848b031e553cc0c24ac3b69598184269a6063a2649818b2a8ffc2e3030b6328c0c5d0cc30332190e895060613d67e81bb8097a063ae66e8185b18906a9d0326ef3b40d2c04ad0316533340c5a8c8d0328a13d40c744cb503157d0aee5aa0611264a818a499ca063c6652818abe98a064d9642818f9e9bc02f90308012e40c506cd9030a1b2640c586ce90316732a40c75ccc9030b73132751206100278818b759620613d668818ef5922062ce670818eb9942063ee660818539902063e167f01849597c062816224eb780c594c9e033c910aee5dc062dd6570184f599c062ce647018eb99ec0612365b01850d9ac065fe21652a580c246ce6031d1b2980c59ccc6031d732180c58acfa0315731677574062dd66d0184f5934062ce675018eb99540614e6650184958b3ba8a030a733c80c5dccb20316733480c7dcc9203162b3880c5baca203156b3080c7ad4820316233f00c22f42bb95e018f6c822e2dc0309b32700c51ccec0316152b00c5454cc0317152300c2254f4031fb32d00c2a74d403330f2500cd3bce4032bff2900c2f7cc40308012100c7a4cf80332f12e00ceffcd8030a952600c5a54e8031e952a00c5654c8030ab72200c7e3cf00314df2c00c7b7cd00317012400c257ce00314d32800c780cc0031fa72000c219c7fff27b717ffc266c6fff1d9b13ffcf7bc285d3bff8f01887fa57ff1e9319ffc301447ff2b091effc50dc5bff1cd71affc555c4bff1fd71cffc534c53ff1fa718ffccfbc10cd21ff8f6b8fbfe2c9e2eff84008dbfe3d2626ff955f8ebfe14022aff8b008cbfe12c222ff913f8f3fe51fe2cff8ae78d3fe13be24ff8bff8e3fe70fe14d2947fcf9fc61ff17a7107fc7e9c7eff169b17bfc266c6eff16bb13bfc7cec76ff237f15bfc2b3c66ff1cdf1c3f48dfe483e3d7f938f8b5fe398a357f9843895fe537e397f9c3f8a5fe16a2317f85b7885fe2e120ae89f3fc7a4c5cff14d31b3fc2a0c4cff0b7f1d3fcbf7c54ff271f193fc731463bd227f8f118f1fe17fe2c7f8fbf8d1fe4e3e247f8e628cd7a70ff1fa7143fc219c60ff099b103fc766c7f7f1f3b17dfc566c6f7f094113dfc2c24777f0ae915dfc2d44677f15d111dfc2efc7b7f29bf16dfc5a0c6b7f1e8312dfc294c737f3b870b974a6fe483e31bf938f886fe2bca3ebf8e628bafe126236bf9b4f89afe3fe63abf95d88ff1a557f1ed7195fc2434457f0b171e5fc2004597f1e931a5fc7edc497f2b3f1c5fc788c517f0923185fc548c417f15cf1f9fc277c5e7f17ff1b9fc744c4e7f14d31d9fc84fc28352b3f84008ccfe3d26233f991f8f4fe15062d3f85678d4fe39be253f85ff8e4fe4316293f8a698c4fe2dd6213f84338f8fe2ce62e3f8ecd8d8fe14e6263f8acd8e8fe3d022a3f8a1082502647f241f111fc9c7c787f15e5161fc7314687f335f121fc8f7c707f2bdf141fcbf7c607f27df101fc763c7fbf37570e474bf7e153e37df9bab87cba4fbf1e931defca97c29a52bdf8bf78cf7e6eae1c2e91efc7a4c7bbf31df16efc534c6bbf17a712efc5a6c73bf16bb14efcc21c59bd31df8f2e8877e3d263edf8f618bb7e3b0636df8bc189b7e17ba3adf8a1e8ab7e13de32df8b6c88b7e3df23cdf9d2f859ea59bf1e5d1a6fc7a4c49bf1ec31c6fc534c51bf17a7186fca97c41bf169b1fafc7f745ebf0a3d1bafc2dbc4ebf16bb1dafc509c56bf16d916ed4cd7e3cba235f8f498f57e3d862d5f8f918d57e2946255f8bee8e57e387a295f8ef78c57e55c2215f8b848f97e295e2e5f85a28d97e2db2265f8e7d8e97e2d3623da952fc200464bf17a7112fc7e9c78bf0867162fc519c68bf169b122fc266c70bf1d9b142fc5e6c60bf087b102fc7cec7f3f159b17cfc7eec6f3f094113cfc5084773f0b0915cfc7a04673f0ae911cfc29cc7b3f0b5116cfc57446b3f167312cfc2ae4733f0bf314cfc5bac633f1e3110cfc588c7d3f0a91174fc7e0c10f1369f8f4989a7e3cfe3a9f8f2f8aa7e14fe329f84a788a7e2a3e3c9f8bd78b27e4d0e349f8a778927e29a6389f8b848a27e3f4e309f84338827e13363f1f8ecd8bc7e3e76371f9cf78b8aa4e3f1e931d8fca7bc563f1e7f198fc797c463f0a7f1e8fc253c5a3f151f1a8fc534c4a3f234f1c8fc7e9c523f0867188fce23c423f08931f0fc266c5c3f1d9b1b0fc53bc4c3f15631d0fc7cec543f0afb190fc566c443f17091e0fc7d14583f09411a0fc5a8415d1241f8f498e07e3efe281f85bf8c07e2abe201f858f8ffbe3a9e2fef8a698dfbe6eae27ef8fd38efbe10ce2bef8a978cfbe133623ef8ecd8f7be3e762def8acd8d7be128225ef85848e7be2ba20ae894f7cc23c63df089310f7c524c7ddf1f631777c7a8c6ddf15dd1377c29ac75df156b1577c59cc65df1f731177c58ac79df17731677ce0447f8d34ef8f2e893be3d2638ef84c08a3be3b0230ef85c0883be2a823f6f98378bdbe1506376f8ec189dbe2f063b6f8ecb8adbe2eee336f8e6788dbe153e3d6f8a6f8b5be2ffe356f85bf895be14fe396f851f8a5be3fae316f8f01885be121a3e6f86028b9be611e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d4b828c7ffca0a339e70a8658146100240518fff9fe4618025f91adc89be4628924f918a849de46721657918e4699e46289a47918eaa9ee463caa150cadc8c2004d7231fff25c8c2304e72316c129c8c5bd454156391840090e462e927d918fff97646dd226d91860093646168275918ea0956463e8265918e68916462dea79918a26966462a1a69918e46926462ac27191a0c8946463cd261918b668542283231fff3f48c2da4bd2315cd0f0e5ba4610024e918f409da4614425691840099a462e9246918fff9ea462a025a918e109aa462aea4a918ee49ca462b22529185b498a463c3a42918ae69f246391a5c91b2489b2463ce24c918ac69d2464d9254918b7a85432c92317892248c5134f12316b50a7056246100268918ba4922463ffe70918f0694246121a6091ad88902462a027f11860097c463b926f118bc893c4670ae77118faa95c46146267119fc491c4614427b118f3898782b62308013588c5d24962374113988d4444a6235d113188c7a0486231d113e88c2c4414615d1184009b4462e924d1185009d4463b9255118534994463cd2451185189e4463982591184609a4465b1a49118a269c44698221508a888c2004c22317492088de844fc230a012f08c2d04dc2316612708c7d04ec231dc92b08c5134cc2315092308c79a498217a118400968462e926a118fff928463d0272118faa9484611c262118564908462b127c118a8e970463a126c118a2693046391a16ccba08c2004a82317493208dff8488231d113c08c2c44b0230a013408c2b2490230a313808c7d54a0233a8b3008c2384802331230bc45ff8610025fe18ba49bf863b924fe18f409df86b3c257e1842499f86c7c247e18e469ef86151a5be18ee69af862ad24be185189cf86398253e1846085132c7c3080121f0c7ffcfbc315cd2ef0c7874dbc30b6926f0c50c4ebc345e12af0c7e34cbc316c105c6517862eaa79e184b887b02b3c3080134f0c7ffc93c30b4138f0c70c4a3c31f4130f0c2da483c3144d3f70c7874bdc31c8d0ae65bb862e164ee194d49db863ee656e18abe99b863c360892a370c55d4f5c31591057a56b863ffe6ae18bba87bb295c3090b3970c742ca5c3170b3170c59cc85c31d733e70c7dccb9c30a6b3670c27ac99c31e1b3a70df984112554e1ba509938611b644e19c789e386133658e18bf69a38614a258c0a470c2004e1c317492870c7ac4c1c309b10bc4503863a0a1444bfb0c242cbec3170b37b0c59cc9ec31f733bb0d9d84aec31e1b243059d8614d64761848d96182f6c31763263056d864bc21dc8b5b0c200496c31f7d39b0c5e14a6c315dd31b0c29ac86c3166b3eb0c59ccbac3097336b0c242c9ac3084b32b05d586138a55618ee2872bacac314d922b0c5884109179618ee282cdab2c31dc50ef35a58641221c3aa4b0d0984100171618a499458611266161a730905862ca67e618f19979863ac66e61990c8208a9cc30ad33b30c2a8cacc35a810411599863b8a0baea330c24742e657a618f56969862b5a17deb530c7a4c94c317a73930c259cbb81526194eb98986163a3702a130c51c4f8c30aa92e30c750428916c618e6d9808298c3148b3a30c2a2ca8c31d733230c7dcc88c31e6b3c30c5c6cb0c33a490aee5a1863fda0a32a430c5d8c112570618b7594186283660618a499018611267fa18e5197e863c666fa1851993e863f060822bbd0c7254af43752133d0c57ec8f4321411f485ee863d265ba185fd9ae8610ce4ba1af6087252e7431d7b29d0c5becc7430b050ea250e8629a67da18ab287252bb4331b10afd5b6863e164da185459d6862ce655a18fb9996862dd645a18a0d9e6862e3659a1945c8288ad34315d324d0c7b4c5f6971a184f58288aa343153330d0c2ccc834308933f50c802414455ea19f389ba863c524ea18f329da8670e23376ab50c70eccd43163b2350c78ecf543169b2d50c766cd543179b2550c5aece543087b2950c5f1cc5431fbb2150c2ae4d9417ca18aa59728612366c40b650dc0843cb94ca1850d8524ae9431cb12a50c2ac4c9431ed1140551286123678a19ec68288ab1430bbd3450c2bf4167948a18f2e9c2863d2650a18452982862d3240a1ba909fc863cca5f2184b29bc8638ca4f218f149dc86387657218b1d99c86127647218b4d9ec863b365b21842d9ac862d764b218bbd9cc863af653218be398c8638ce432194449f4862e0a5d218a699b486167a4d218e3185a12ea431e5d2a90c7254ca4328632290c57ecf2430bfb2c90c5a6cd2431d9b2490c55ece2431dc72890c26ecc2431d392090ca224fc4314b92f10c5b64dc430b3d2710c5c14ec4315bd0b42558863cba66218e1d9188614767a218b1d968862d366a2184cd928863b3672218b5d948863cf66221857d908863af67c218be3970863a726c21858293086133274218b5c950863a8a6421859e9108613fa1ef8bc10c7974b04309bb3410c5f1c461548219685852e2e04316991abb5408613da1c5cb010c72c4804332373fe0c7b4412815fc18f329bf0613a24fc18e4a9df0652ee1cb0abe0c7c2ccf830a8b23e0c59ccf7831f732de0c506cd783171b25e0c524ce783089329e0c5a8cdb8163c1840a90f0611267dc18a9985192bb831eb30a695b70616c61652a6e0dd104eb8308a52ae0c766c4e0165c18f499170617b679c18fed967062d3669c18ecd927062e7671c18bd39470617f661c1857490706392a7ec18b8e97b062d4a14d2b760c22949d8316990bdc5db062dd656c18a0d99b062c4646c185698524af5831fe12d60c7b8412816ac18b758588a958308673960c82ac53a152c18f4c82502c5830a9b2160c566cf983169b2e60c766cd98315fb2660ca744e9830ba90e4a553062c4664c18a4991306112678c18f198eca2b1831d3b0bd45a3063d2648c185d49c3063d4a50c19a8d85172c1831e932060c2eb4fe8329d72fa0c2504de830b7127a0c2d24ee8322372ba0c2f6cce8336a123a0c7fb4f683169b2da0c74746df56b418a6d92d062c762a3ab9a0c566ca683) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c8f3944c2ecca51343713144c766c85131e873e44c7b1cb91360893644c752499130bdb3a44c5a6ca913157b3244c73ec89130aa73c44c2c14b11350893444c5c7491130b1d3844cdd3cfe1150898f619ac22c11317092044c7c24fe1317cf2f84df8242a5d6f09b98493c2686e277098ecd95c263d0e67098f6391c263b7e7b098f6196c2696126b09b404851729613171d3dd05cc263cba5309858c98c262e32430985d99f426e2125d098ea49b426bc124d0985ed9d4263fb6550984f6994262d3645098ecd9e4262cf659098f639a4262df249098a7485172e21317092884c7c24c2131e8f2084c753cfc13234f1c47578263d866e098ea493826520e1fdabb04c2d24ac130bdb3304c5f6c8c131fdb3d04c5a6cb413099b3504c766c94131c3b3904c261ca41317a73104c5e1c84130bfb3e04c7a1cb8131ec73604c78a4981344093a04c73a4a8136f813204c79943e5d44098f619e026392a5809b8049a02613da148ca404c7314112570098f499402628ba60098b8e90026163a7ff18f4697fc62a9a6ff1841993fc63b7e14d2bbf8c7974afe31e9333f8c7b0c8fe30bc93df8c77b4b7e31f7135f8c2d2497e30bdb39f8c5f6ca7e31fdb31f8c20ec87e3169b3ef8c266cbbe31d9b36f8c5e6c9be30a9b3af8c756cabe3167b32f8c261c8be317a73cf8c74ecb3e3140734f8c5e1c93e314a738f8c7a1ca3e31ec730f8c56ec83e316273f78c5974bde35cf13778d53c49de3093d3b78c760cade317833378c2f748de3143d3d78c7cbcb5e31c833578d8bc495e315f93978c7be4a5e316a10ee858bc6282a42f197fd9f3c6bc020940ae78c7974d9e31e932678c5c8ce9e308a30aa6553c63d8664f1a478913c63d1a78f1b460963c62f5268f18aa88523291e31e5d3878c5534a1e3094d3078c51f481e34f713fb8c5ea4bee31dc137b8c7bd417a94f718f499ddc6106657718a528798acee315dd23b8c5d0c14457b7184ac85772b6e31ffd35b8c52e496e308b939b8c7a64a6e309a104a058dc6fa623eb0a1b8c566cfae31fdb2eb8c7524dae30b4926b8c2c2456417571bfd88594aaae32ca10a5c595c61382457184f89e5c613da1d50acb8c21ecd2e3147b24b8c5a6ce2e3099b28b8c70ecc2e317db20b8c77ecfce31e292f38c85dc3a916e718b54939c63b52767185a4959c62cba667191e887f6a8ce31e933d38c794cb4e31fed10cd5a9c6c4821d48a538c5da43c5172718b549ab42a4e31cb13138c2ac484e332373e38c71445e015c718f499b1c6ec624c7191189f2c2e8e31e932a38c7d6cc8e31cdb2238c5a6cf0e3179b2c38c70ecd0e317a72438c5fece0e343a10f14541c62d3660718fad9890280e3258b0e2e5fec638861622afd8ce06cdf631d4927d8c7aa4ef6362412bd8c7a4ccf631cdb23d8cf4c4f763179b2dd8c70cc7ee16bb1854d92ec638762f00b9d8c7974a7631f5b31d8c536c8763169b3ed8c766cbb630a9b36d8c771c9b6309bb3ad8c22e4ab6314b932d8c26648b631e993cd8c2cf4b3630bd904a05a6c62b3649b184dd9c6c6117251b18a5c986c63db252c0a0d8c2ab4fd63172d048757ac62a7e6eb1850793ac63b5e76b18e7895ac610da381ab358c22943b5d46b18fb199d82f563160d049f56ac6dfa20a22b558c248c956315233958c7c4ca5630bb31bda58ac6176642b1bb808588af9635fc12e58c7254d96321272658c5fece9631ed12a58c5e6cb5a164b18563912c642825430bc58c231cb16348b13458c266c3d3548b18fa39c2c6118e50b18b4d982c6133640b18fad9fcc614766a40af98c7974de631ec32798c5854ee631fb32b98cb804ce631fa72398dd8c4f663099b2d98c2c64d66317192598c58f4e6631e7b2998c5c9c5575633184b18724a866308b5053a5f4c63b365d3184dd8c21ada631e932698c2594ea6308b32a98c52ccca631ef92298c2974f26320910b3d564c63d2669318e32924c63dc64ba0b898c703ca26317ad0f07584c6dc621fdea098c280cfc6308030aee578c691c21c36b718de9849c6317ad0fdf5d8c62f4e56318433998c638ce46318b4d9e8c63b365a31842d9a8c63eb64a318acd9c8c612766a40a918c5aec610d62318f2e908c63b2a7c3185ca970c63f3e6c318f2f930c62f5a2a9aba18c266c2ccd54318563990c6138e44318b4d9e0c62f3658318e1d9a0c639b66a40a418c7354e06309ed05fa540c6158e165cb018c7a94d0c140318a6d9ff46d6825fd1852882ac2dfa34bd127e8c594cefa3091b2be8c746ccfa3167323e8c75ccf7a3141b2de8c79acd7a35a81044952f462e8673d18f1994f462bba63d1ac688224a87a3154b3ee8c246cbba3165336e8c230c9ba31fa50bbc5d74613320b3caae8c7364cba317630b99517462e9279d18a0d967462ce669d18af9927462c9671d18aa59474614d661d1848d9074629367ed18aee97b462ca66ed18fd293b463ac676d18b9995b46397266d192a691b4653167ad18ab485342b5a31cdb0e585ab4613524ad1a22082ac2e5a30a1b2968c75ccc5a30b8b2168c2f2c91a17cd18a5c9734611726cd18ae08da0299a31e5d3a68c7b0ca9a30b3d3268c720c89a31dc73c68c5a6c284d58d19178829aad1a30bad100d523462e9270d18fff94346144a60d18a64903462d927f518bf488d5abea3174937a8c7ffc9ea3151d3ba8c71a4aea31d69040a59d46d6a20908a3a8c5a8c10997b518f2e96d4616323a4ab5a8c5d2496a3086912c25cd46100253518ba498d463ffe43518e129f5462dca5d5185b29b5462ca64d518b929d5463da655518ee9995462ba64551b4d09e54649ae5951ac489a546162e49518aba9c5463b925151b1c898546c4a2415184249f946aca25e5186009b946b7224e518e689d946af224190ab28c2004cca317492328c5644f4a31e812d28c79c4d4a308a12528c55a4e4a31dcd2928c2a34f0a162518400909462e927c518f3497146c0a26c518ac8931463d0274518504951463be264518546911463ce278518fc696146e0a2685184da921462c1a) (ReplayFast.packedGroup 6 0xb2b378cc72ac9e3315ab3b8cc51acae330a6b338cc2dac8e331feb3d8cc246cb6331e81358cc723496331421398cc7884a6330a21318cc7084863316213e8cc7ad4ba330855368cd80649a330a233a8cc7bacaa3309eb328cc25cc8a331d733c8cc282cb233082b348cc21ac9233089b388cc286ca2331571308cdb0648233095d3f0cc7154bc3308bd370cc72f49c331d133b0cda864ac331653330cc73b48c3309333d0ccc454b4330b690ee45a8662e924a198fff9c8661326521985e99886639c6421985769f06644425c198fa485472d8331749260cc7ffce83315dd2a0cc5354c83314fd220cc584cf0331d632c0cc7d8cd0331653240cc710ce0330bd3280cc53b4b6c1601985a190066bfd27fe993ab929a2bfd3174937f4c21b49fd35ce93bf4c79f4afd3095d33f4c7d0c8fd3157d3df4c5d0cb7d3165335f4c55d497d3419139f4c7724a7d34de931f4c2b4c87d31c433ef4c744cbbd314d536f4c863438354de98b119d7a63dd655e984b9997a6105645e984559e7a629aa59e98a769a7a615ea49e985489c7a665a251e98bdf987a6fdd241e98e7882ebafdd30b492f74c20ecddd3179b2774c56ecedd330872b74c7974cdd30b492374c2f6cf5d317db2d74c5a6cd5d3099b2574c2a6ce5d31dc72974c516cc5d309412174c2cf4f9d31f990410573a63ffe6ce98aee933a638aa74e9845e953a6397a64e98b11913a63dd678e984f5963a612e668e98eb9923a610d670e9844d943a6143660e98e89903a63c667f698b2997da639c66f6985e993da64442776985b695da615da6769850e91da612527b698a2e96da6158e6b698f6392da62d3673698ecd94da63876636984dd90da63c527d69984390dc2bad3080136b4c2bcc9ad31fcb3ab4c5bacaad30beb32b4c506c8ad31f613cb4c588cb2d30a2334b4c788492d31eb538b4c22f4a2d314d530b4c710c82d309a33f34c744cbcd31e333734c55f49cd368490b295d9a6106256699e84999a6cf92466985d99e9a6e7525a698b62929a2d4d31c653fd4529a62bee72698447949a62e1e626984fb909a6ef927c698e32971a6ff521df6b634c76d498d332470ada5d1a6100254698eda991a6df5244698e609e1a67c0e0a6aac34c5774d0d317430b29521a63b6a70698ada941a629aa60698ebe901a670121fcabfd4c2294bf5316993a905bea610024fa98eda9dea62b6a57a9931099ea6398247a98aee9eea62a625ba98ebe9aea628164ba997ee8288ae753502929d4c2584c7536da921d4c59ccfb531f0b2ed4cfb2ccb516da98b15936a62dd675a9bb60956a64c425ab0b2d4c29ac8b5376a93cd4c76d4b353092b34d4c54ac93531d7338d4c2dcca35309eb30d4c586c83530a233f54c224cbd5314933754c78cc9d53157d33b05daa6100256a9903a99aa6398246a98aee9eaa62a625aa98ff99aaa628164aa98eb99caa63ee652a9849598aa63bd642a98ada9f2a63afa0a22ae54c2004d95317492654c2fa4e9530b612a54d50a4c95344812254c588cf1530a232c54d0ca4d15376292454c59cce1530a732854c7b2cc1530a6b2054c246cfe533b472f94c7a04de531f492794dcca4ee5308bd2b94cbd54ce5315dd2394c56d4f65317432d94c24acd65316532594c5194b2817329840094ca65e126329849089e22865359293e94c76d4ba5315b53694c22f49a531d7d3a94cbd54aa5362293294cb85c8a5316733c94c7f2c29a959298b159a4a6125649298a959c4a62ce651298eb9984a616e6412985399f8a6768e5e298ff99b8a616164e299ccb854c2ec5317492b14c7bcccc530bf32314c242cf453162b2d14c54c4d45314492514c76d4e4530b292914c7dd42f2162298400908a614e67c298535970a63d026c298aee930a63fe27429845e89e22a853380d3214c76d48853162b3c14c24acb05316733414c75cc90533b473814c7fcc7d415029be40980a6890240298a499ff262c465fc985119bf2615a64fc98f9e9bf42ef9316c52be4c731417ed67c98f2e91f263d267bc9843696f26efe26bc9b26492f263a7a73c98f9194f26294663c98a5790f2617667dc9bd64977263c526dc9a1b8937263cca75c98ecd957263d8e65c9b0e49172614ba79c98a2e9672613da69c9af04927262e1271c98f8494726a9921deeb0e4c23a483930b1d3f64c7524bd931f7f3764c2f6c9d93234f3b64c5a6cad93388f3364c73ec8d930b450ef75eb2638765ac98b1d9ab262d364ac98ecd9cb2617b652c98acd98b263a9242c985a49f32629e25cc993609b32612824cc98ef79d326291254c9bf0487dfac9937e492264d2324f19316cf31b8563263a8a68c9b69885f8a919340c93864d0dc4a1931d9b3064c76fc7d6140c98f499fd263c525f49969b9bd2638764f49851d9dd262c765749849d99d262d36474984cd9ed263b365b49842d9ad2617b64b4985639cd263cf653498e3398d263a92434985a49f5262cba5d49852e9b52629e24d498af69d52612825549bb44995261342454985509e526e29259498a699a52612ca4949855993502e2931e5d28a4c7a4cc2931d8320a4c5e0c13f17e498f6197926ec126e498e789392629e27649bfc495926e81266498f149192638767a49851d969262c766a498b4d92926133672498ecd9492617b662498b5d909262d0e7c49856397126118e6c498acd931263a927449bb449512612ca6449984391126128278498a4496126113a6b08b424c246c90931d1b3824c59cca0931d733024c5bac80931e6b1ad85fe263cba5f89b5449be263c524f898e1d9de26147657898b1d99e26127647898b4d9ee2613365b898ecd9ae2610b64b8985ed9ce262bf653898b4398e26158e438985ad9f6263cf65d898acd9b62638ce4d898ea49d626392a5589bb449962693124589858c9e6262e3259898fc09a6263ba216f8a4c4c7974e3131e9328c4c7b0cc313094120c4d3504fd131d832f44c5a94dd1314d32744c2accd61176898e4795a2617666689936091a2612827a898be796a2629125f08b544dbc249513))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e052682c75f4ea0b157d2a82c224cca0b1c1b2282c286cf20b161b2c82c25ccd20b1d732482c2dcce20b082b2882c27acc20b152b2082c588cfc0b1eb52f02c710cdc0b1f410a6a53816100276058511958163dd6660584f5918162bd67a0584b9968163ae66a0585b99281613e672058415948161156620584959081614367c058be59701611266c058a49930162efa74058fbe9501611c664058569910162da678058f5a960163e8268058a6a920163d0270058e10940169ff260058ba49001639727ff985bc97fe628ca6ff98fa491b829ff308153bfcd9fe4aff31575057a59fe62e9247f98a9485642f7f339052d5856fe686f26bf9a3bc92fe6132673f9a8d094fe6bbf263f98aee90fe6dfa27df9bc50829aabbf3080136fcc81d49bf358f93afcc7cf4abf3149332fcc506c8bf31c1b3cfcc286cb3f3161b34fcc59cc93f3097338fcc75cca3f30b7330fcc29cc83f3160b3f7cc7e2cbdf3142b377cc72ac9df315ab3b7cc5b2cadf30bcb337cc27ac8df3152b3d7cc9b24b5f32cd7357cc723495f30a23397cc8284a5f31eb5317cc74cc85f31e333e7cc7884b9f31e35367cc536499f309cd3a7cd93e4a9f324d733a8593e649ae44f98ba49e3e6cef20908ac7cc2004d1f31623247cc5bace1f309eb287cc59ccc1f31d73207cc50acfef3092b2fbcc286cdef31eb527bcc224ceef31e212bbcc2d8c3c6967798fa487c928ef316533dbcddb04b6f3167335bcc29ac96f3676139bcc5774a6f3149331bcc802451414379848d9f5e63a365d798b399b5e63ae64d798b759d5e6283655798f35995e654321622a2bcc7a4cf2f315e52cbcc7794d2f3176524bcc7394e2f316c528bcc7314c2f30ac520bcd1ee4fcf315572f3cc795cdcf31437273cc7f5cecf30b572b3cc5d5cccf3086d233cc73c4f4f336412d3cc2d24d4f31d9b253cc2f6ce4f317db293cc58ecc4f30b3b213cc2fecf8f31e872e3cc7b1cd8f30867263cc5a6ce8f3099b2a3cc261cc8f31407223cc5e1cf0f314a72c3cd7ee4d0f314d3243cc5994e0f31c95283cc5294c0f33eb1203cc78a4ff73171d284457ee62bda6fb98e5293ee6446e77b98e4a95ee614ca67b9aa78878a28f7308013ddcd54e4b773162335dcc5bac97731eeb39dcc27aca773167331dcc25cc87731d733edcc57ccbb73160b36dcc7c2c9b73098b3adcc7e2cab73164b32dcc552c8b73142b3cdcc2cacb3731cab34dcc56ac9373146b38dcc29aca3731e8b30dcc22ac8373086b3f5cc75acbd7317eb375cc24ac9d730a1b3b5cc7234ad734499335cc30048d731d413d5cc7d04b5730b41355cc5d0495731eb5395cc72e4a5737b39315cc577485731cd93e5cc7af4b9730aa3365cdf284997316133a5cd9d84a9734a69325cc21b489737f393c5cc55d4b1731e35345cc73d4917309cd385ccad44a17315f1305cc8b04817327710ea45fce62e925f398fff9bce68e724f398ee49dce6155257398e7699ce62aea1cf4a39cc58743c697b398ba496ce63ffe6b3984ae92ce6106a73398bbe94ce658aa63398a8490ce63a267d398e68974e613466d398b69934e613267539855496d82aa730801329cc7e0c8a735a393c9cc7d04b27308bd349cd12649273162b389cc78aca273092b309cc59cc827309733f1cc75ccbc730a6b371cc246c9c73082b3b1cc27acac7315dd331cc53548c730a233d1cc710cd0d15a39adec9a8e628864a398e219c8e680725239a41c988e6144642398b759f0e63dd65c3984f59b0e62ce64c3984b99d0e63ae65439848d990e62fd64439850d9e0e62ca6583984d19a0e63ac61d12a41cc75f4e0731743281cc7ad4c0732f070b29500e6d0927fd98aee97f662ca66fd9853593f662ce677d98b7595f6617d667d98a0d91f6614467bd984d193962b7b365d92acc5af669bb24bd98aee9cf662cd653d98f3598f6612e643d98eb99f76610365dd98e8d9b76639c67c58a6ecc210cebb31f3d2aecceff43a2565d984009176656a279d9bb2c9676612ba69d98421927663e7a71d9b8ac94766893261d98f5a9076618027ed9b5ac97b662ca66ed98a8d93b66163676d984b995b6616e666d98ef991b6610967ad98ea596b6639d66ad984a592b6639b272d98a6194b66397262d98e3c90b662af27cd996769736616a26cd98fd493366396274d98fad9536611b664d98a6d9136639b678d98b4d96366133668d98ecd923662f3670d98e1d94366177660d98a3d9036613767f5984e397d663c526f59984393d663bda77598e2895d662cba6759843691d662e1e7b59855c96d66154a0878b5acc78cc96b308c339acc74cca6b31d1331acd29a486b3141b3eacc21b4bab3167336acc8b049ab3142b3aacc72acaab315ab32acc766c8ab31e353cacc7234b2b31fdb34acc273492b315f10ea45c5662c5651598a95985662ce6415985b99f96612365e598b0d9b9662ca64e598f198744aecb35c592b2cc7ad4ccb3162b232cc54acf4b316732d2cc2dccd4b30a6b252cc246ce4b3161b292cc5774c4b3157d212cc5d0cf8b33b290e895716610026c598f10931663afa74598aee9516614d664598b35911663cd678598b399616612e668598eb9921662ed670598ef994166109660598ea59016639d67f998f2597e6639b26f99a6cc93e66397277998abc95e6659da679985a891e663f527b998e5896e663eb66b998e6d92e662d3673998bcd94e663876639984e390e663c527d998ef6976662cba6d9984368583a9b3314c33accc264c14855599840099666144645998b759e6663dd6599984f59a6662ce6499984b99c6663ae651998a159866614d64199848d9fa662fd65e9984959ba6614364e99a24c9da663d6a5699860099a66953246998aee9ea662efa5a998e899aa6615a609a2a54cc2574e5330843294cc7cf4c5331e35214cc594cf9330b630e8957266397e6c99852793266117e74998b17952663b5e6499b53487dba893308013c4cc5d24b1331fff344cc731491330ac5384cd75a4a1331673304cc29cc81331f0b3f8cc262cbe33) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e213d0ac506cb42b1c1b350ac286c942b1673390ac25cca42b1d73310ac29cc842b09ab3e0ac21acb82b0bcb360ac7a04982b0b413a0ac5134a82b1eed320ac74a4882b1ca93c0ad97941029581584009a0562bba481585359c0562cd650158f35980562ad640158b399ff9612e65fe58eb99bf963ee64fe58b159df963d5657e58ac599f963a9647e58ed59ef9639d65be58a459af963c964be58bb99cf964d9253e59c0898f9683ca43e58e5a9f7963c425de58f409b79616824de5a8f29d796dfa255e59ea699796398a45e58f279e7963b7e59e58bdf9a7963c5e49e585d79c796d4d208eea8f2c2b4cc3cb09d30a265079610027ee58f5a97b9610aa6ee58fa093b9628aa76e58f4095b96284266e58e1091b9614427ae58b1096b96f9ca6ae58b2992b963c6672e58e9994b963b9a62e58f6b90b9656a27ba4be72c264cb9cb76c13672c72e499cb17653a72c55e4298554e58aab99396286e44e58feb9e39616ae58e5a4508755ad1cb41452472d4d94e1cb7565055f54396eeca60e5a4429039614467f658ada97d963dd66f6584f593d962efa4484bbb2c75f4aecb157d33b2c5d0c8ecb15b53db2c594cb6cb152b35b2c2b4c96cb0b7339b2c586c3a255365848d98d963a3643658b399f5963ae65d658b159b5962dd64d658f358991aeacb61652ab2c56d4cacb162b22b2c54acf2cb48852cb2c59ccd2cb0b7324b2c29ace2cb161b28b2df4942bb96165840090596acca7e658e1a979963afa6e65a44293996978a766593c3876d2accb08013332c57748ccb0a6b3d32c59acb4cb1e6b3532c55ac94cb16733932c25cca4cb1d733132c7dcc84cb0bf33e32c58acb8cb16eb3632c506c98cb158b3a32c522ca8cb17733232c76d488cb3fc73c32c288cb0cb08553432c515490cb1e553832c7a04a0cb14213032c5c8480cb1d213fd2dd694bf4b2b5137d2d5e949f4b6fd13bd2c5b14f74957a584c999e96ed8247a58e629af62f74b17492dd2dbf44d74b165325d2c5794e74b176529d2c7314c74b163321d2c74ccfb4b0b692ed2c7724db4b092926d2ded44719575a5b540956962bca65a5849887b5a8b4b50253cd2c588cb34b16eb34d2c7bac934b09eb38d2c59cca34b097330d2c75cc834b1f0b3f52c262cbd4b0b2b3752c72ac9d4b146b3b52c29acad4b0b6b3352c246c8d4b149b3d52c22acb54b09ab3552c21ac954b1d6b3952c226ca54b092b3152c286c854b64a53e52c76d4b94b74a53652d6714994b5dc519f85d2967d9654a5b7d491202c94b6fc52252c9b24f14b57252c52c783cd14b0a7f2452c79fce14b094f2852c275cc14b77052052c7314fe4b14ef2f92c5ebcde4b74412792c2294ee4b55c11fa055c9610026725a71291c963d6a7b258f2a96c962caa6b258f4092c962bba73258e1094c96144263258b1090c96ea4a7d258ba1974962afa6d258b29934962d461d12ba92c5d24aa4b1fff3292c53f48a4b1d633c92c7d8cb24b16533492d8ac4924b1e1d3892c5a8ca24b15e53092c5d94824b1ce53f12c2f4cbc4b0b693712c23b43b914e2584009d8962e9256258fff99896396a46258f109e8963d025a258ea09a89616824a258ba09c896904a52258aee988963afa4225841a9f0962efa5c258aba9b096151a4c2584499d09639ea54258bc6990968ea244258bb29e0963dda58258b299a0963e924660a412c7a8c3d797025846682a32a04b0a733012c55cc804b16733fe2c75ccbf8b16eb23e25bf1670224fc584b09df162ae657c5a24099f163ae647c59b4b8588af78b17492de2c52a4d78b0b290a2652f1614e673c5a0c2855caa78b1c4331e2c5154878b1eb53ee2d20e491095dc584009b71656164dc59a8e9d716386a2786aae2c2634cb8b766922e2dbc14f38b69452ce2c2004d38b174924e2c7ffce38b0bb328e2c588cc38b2b0b20e2cd474fd8b16eb2f62c7bacdd8b09eb2762c59cced8b09732b62c75cccd8b0a732362c57ccf58b160b2d62c7c2cd58b098b2562c592ce58b154b2962c72acc58b15ab2162c51acf98b0a6b2e62c7facd98b0a0b2662c7a2ce98b086b2a62c5facc98b089b2262c24acf18b0a1b2c62c7234d18b53452462c5774e18b1cbd2862c7154c18b09552062c81d4fe8b1d132fa2c7a04de8b15e527a2c5d94ee8b1ce52ba2c5b14ce8b1cc523a2c5c84f68b1d212da2c50d4d68b157125a2da864e68b66190e7154d16100263458e1a90d162efa7d458f409751611266d458e60935162d8275458af2955162eca65458e72915162d8a79458e629651639727b38b4a2c7e0c928b4e8538a2c2ecca28b414530a2dd9143dad414584219f916117a5e458f9e9b9163b6a4e45b8ac92212ec8b08012b22c5d24cc8b15dd2322c29acf48b166b2d22c79acd48b16732522c25cce48b1d732922c5a2cc48b162b2122c5bacf88b0beb2e22c506cd88b158b2622c522ce88b1d1b2a22c76d4c88b15b52222c288cf08b08552c22d8614d08b09932422c2b4ce08b1c432822c274cc08b15d32022ddb04ff0b1d132fc2d21a4df0b15e527c2c5d94ef0b16c52bc2c7314cf0b1cc123c2c5b04f70b0aa92dc2daf64d70b1dc925c2c7334e70b0acd29c2c7ea4c70b2b5121c2c2da4fb0b0b512ec2c72c4db0b1f5b26c2c236ceb0b169b2ac2c266ccb0b1c3b22c2c721cf30b1e292cc2c77b4d30b1c5124c2c7034e30b1cbf28c2c22fcbd616185bdec8594a830b16733f42c75ccbd0b16eb3742c746cbe094e8584ae9da16f90a56858ae199a162e8646858abe9ea163afa5a858ada9aa162c564a858a959ca162ce6528585b998a16123642858b0d9f162f90b48852e42c56d4d90b177d2642c2ecce90b0a232a42c7bacc90b09eb2242c25ccf10b1d732c42c5facd10b0a1b2d4c522162c5670858495942162ce660858eb99021612367f0584f597c1641f60a22b782d15e4ee094f058ea087a02ee0b08012b82c2eccce0b5bf92382c2574f60b2fa52d82defe4d60b09932582da684e60b76c12982c59ccc60b164b2182c552cfa0b1ecb2e82c2cacda0b) (ReplayFast.packedGroup 6 0x89cb3fac7a4c8feb0b433dfac78ccb7eb1eb335facac442ca54bf58a1d9cfd693ea53f5842d98fd62a0643f585d382a4afbeb1e932efac2d24dbeb1d4926fac53c4ebeb0b712afac78a4cbeb1f6922fac23a4f3eb1c952cfac5174d3eb1c330e0e527d63cba71f585ed947d6287661f58b4d907d610b67ef58ee397bd6174e6ef5859e93bd62e060a92bb7ac246cadeb1d1b337ac59cc8deb1d733d7ac5bacb5eb1e6b357ad6a0414454af59b2b9d9d2e5eb1f0d1ce054bd6161a6440b17ac569c85eb46753e7ac540c15255cf58bd39b3d610ce4cf58e339d3d62d3654f58ecd993d610b644f585ed9e3d62b3658f5849d9a3d6169248f58ea49c3d6128250f58f84983d616e21e28a07ac269cfeeb1da72fbac2e9cdeeb169b27bac5e6ceeeb085b2bbac2a6cceeb1dc723bac56ecf6eb143b2dbac2504d6eb557125bac2f041691737590ab870e2a6eb1c3b31baccdcc69214375847195ad2faeb14f12ebac2754daeb1e9926bac2d24eaeb08212abacbc0c2fb56575854d915d62b3679758b4d965d63b36697585ed925d62c76717585a4945d63a9261758fb8905d63e121e28bf3ac7a4429e95e758fb19b9d616c650d4a73ac52241281767585a4959d653a2667584d48fac28ceb1e5d3d3ac5f1cb4eb15a7353ac2cf494eb0a93393ac56f4392552758b4d8771ac4eb09ed213ac7354f8eb165d2e3ac2b1cd8eb16c7263ac5a6ce8eb099b2a3ac7c1cc8eb1c87194a511d639aa78758a78961d638ea68758ad08250290eb1645383ac5d94388950758a23981d62d360bdaa03ac7974ff6b55712fdacb284df6b1c7d0b4953ed616c277b585f482e22af6b086333dac724c8f6b37913ddac769cb76b1f0335dac7664976b179b29da5ced6298a1f84a9dac56ec297163b591e885172876b141b3edac706cbb6b0a1b36dac586c9b6b16733adac25ccab6b1d7332dac2dcc8b6b091b3cdac20acb36b09ab34dac27ac936b152b38dac288ca36b174330dac75f4836b16533f5ac7ad4bd6b1c43375ac274c9d6b0ad33b5ac7e3429a956b5a86a99ad6132663f8a35ac7a4cf56b7bd52d5ac7894d56b0925255ac5494e56b1d25295ac205cc56b0b8f215ac207cf96b169f2e5ac7a7cd96b0b9f265ac7254e96b0bb32a5ac57ecc96b1dfb225ac2fecf16b169b2c5ac266cd16b1d9b245ac73ece16b1dc7285ac51ecc16b09bb205ad54d4fe6b6f352f9ac2574fc696f35a86a93cd613267735b1fc95cd6c66a6735a81291cd62c467b35ab6a96cd670226b3584f592cd6ee0a73358eb994cd63d464ca0b19ac7e0c866b41453e9ac510cba6b161f369ac21e49a6b65d53a9ac594411ad55358f2e994d62d8a45358e629e4d6dfaa59358ffb9a4d62ade49358b579c4d6167a51359715984d63bb24135844485512fc6b1e5d2f1ac79f4dc6b0b3d271adbf54ec6b2fa52b1adefe4cc6b0993231addb04f46b16732d1ac7c2cd46b5835251ac7e0ce46b1c43291ac2b4cc46b161f211ac524cf86b161b2e1ac21e4d86b0b73261ac5944e86b152b2a1ac235cc86b3ecb221ace044f06b74692814560d62c466835b158920d613d670358eb9940d6143660358449900d62efa7fd5958597f5670227704b7eac5b149fab1cc53beac7fdcafab156f33eac5abc8fab360b17155ef56162e5bd5852f90352d7ab080125eac29cce7ab1e7329eac55ccc7ab177321ead1404fbab16732eeac25ccdbab1d7326eac7dccebab1e212aeac506cbda965d59c089175628c279d584b0967563ce669d58ab9927562ee671d5a28094756f90261d584b9907563ae67ed58fb997b5638566ed58e8d93b562ad676d5a54c85772adab2287336ac588c8dab351d3d6ac5bacb5ab1673356ac7c2c95ab0a6b396adfd54a5ab15dd316ac5954b38942d58fc19f356a6ca5cd5a8729b356131a7564a66ac29cce9ab15732a6ad2f14c9ab1673226ac75ccf1ab157d2c6ac5d0cd1ab141b246ac746cf8b170d58e218594aa1ab437923bc583563a361652a06ac56fceea97f55840097d567d966f55a24093d5639821530bbaac2004aeab55c533aac2ecc8eab45a53daac7e0cb6ab68e535aad095496ab091b39aac746ca6ab167331aac75cc86ab162b3eaac7aacbaab176b36aac5bac9aab0beb3aaac506caaab157332aac2aac8aab1e6b3caac288cb2ab7a5534aac577492ab437938aac22f4a2ab1f3d30aac731482ab1eb53f2ac744cbcab1e21372adc0949cab1e333b2ac7a04acab4dd9332ac2d048cab5981055f5e95612ba5a558ebe9a9562afa4a558e899c95615a6525584d198956a78a0a42a12adec54f8ab095d2e2ad5654d8ab7c95262ac2004e8ab4d952a2ac75f4c8ab0b7d222ac55f4f0ab17432c2ac594cd0ab0ad3242ac744ce0ab141b282ac586cc0ab1673202ac2dccff2b0a732fcac2d2cdf2b08cb27cac54acef2b38112bcac7414cf2b1eb523cac555cf72b14372dcac7f5cd72b0b5725cac755ce72b1f4129cadfea4c72b1e8121cac2694fb2b1c652ecac2884db2b16450bab53656978a75959c0887b5aab2b083132cac20048b2b7c953ccad1794b32b08e334cac7314932b7bf938caddb04a32b2fa530cac224c832b77053f4ac264cbd2b1673374ac586c9d2b77013b4ac2d2cad2b08cb334ac2dcc8d2b0a233d4ac7414b52b152b354ac75f4952b0b7d394ac7114a52b1eb5314ac2884852b1f410f405f2563e865c9585119b2562dd64c958f759d25613d654958b399925612e644958eb99e2562c9658958aa59a2563ed648958bf59c256143650958e5c98256ee2a409585699fc5613465f1585219bc56f9424f15847e94f12ee2b1d132b8ac524cce2b1f7d238ac5d943af17b15840096c568a2a6b15a44292c56144673158b7594c5613d663158b3990c563ae67d158a159745614d66d15850d934562bba7515845e954563d6a65158f1092a628a2b08013c8ac5d24b22b1fff348ac2afc922b5815388ac5954a22b0843308ac510c822b1f3d3f0ac594cbc2b7159370ac78cc9c2b0b333b0ac230cac2b1eb5330ac744c8c2b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46ed8e219ebb6397e5aed8b4c9abb6a9da4aed8a3c9cbb62ef652ed8fbd98bb62aa242ed8b4d9f3b613365ced8f149b3b615364ced8bed90102e9db17bf2276553b62d3264ed845285a1289db1fff3c76da9b4b1db7d6d3476dfdb491db16e73876c233ca1db1c6d3076c29b481db40d50a275fdb63ffe5f6d84df9bdb63d264f6d8e369ddb6175a576d853699db6b61a476db5269edb62ede5b6d8fef9adb616c64b6d8b299cdb62b5e536d8e6998db6114a436da7e69d102fadb1fff2eb6c2a5cdadb174f26b6c23fceadb1c6d2ab6c2eb4cadb086d22b6c20fcf2db097f2cb6c21fcd2db0b6324b6c7d8ce2db165328b6c5774c2db086f20b6c29acfcdb26ef2f36c59ccdcdb1dd72736c5bacecdb16232b36c710cccdb0b3f2336dd104f4db16512d36c5c344b956a6d8f49929b63ffe726da236949b63cda626d84b6909b62e9e7c6d847f971b628ba6c6d8f63931b63b36746db526951b615de646d9b20821ba88db5fad3c36d41b4b0db6a4d0f475a1b629a6486d8bd39c1b62d365230a836c5a3cc0db30872036cf104ff5b14a5137d57eb63cba6fad8fff93eb6382677adb11695eb63d2e67adb60691eb6d49a7bad8b7796eb6b55a6bad8ea492eb617b673ad8fed94eb6107663ad8b4d90eb63b367dad8bcd976b615366dad8e1d936b639f675ad8ee3956b62f4e65ad85fd916b62b7679ada356966b6e35a69ad8f3e94a32935b16c335305c6b63cba51ad8fff986b6e65a41ad8f149fab628de5ead85329bab6168a4ead8fa29dab6392a56ad8f8299ab63bb24820a356c7ffcf55b54ad0a1f56ab63ffe6aad8b8492ab6391272ad8abf94ab63ec662ad8a3790ab66c827cad8ecd972b62c766cad85fd932b610ce74adb996878a2a95b08013256c7524895b0bdb3c56c5f6cb15b1fdb3456c5a6c915b099b3856c766ca15b0a9b3056c70ec815b157b3f96c73ecbe5b1dc73796c5e9c9e5b145b3b96c2fecae5b6a2d3396c78a48e5b732d3d96d3434b65b792d3596c7a04965b0b71151f5ccb63d26532d8fff98cb62bba432d85359f4b62ce65d2d8a379b4b62dd64d2d8a529d4b61446552d8e4a994b63c66452d8b329afd2f25b08012c96c7974d25b1fff2496c79f4e25b157d2896c5df4c25b4d0d2096c2cf4fc5b48852f16c7ad4dc5b660d2716c7a04ec5b08552b16c2f5ccc5b14212316cbfacf45b09412d16c2e6410416a2d8532928b6168a722d8e4a948b6114a0b04b116d2934845b15dd3e16c29acb85b166b3616c59cc985b09733a16c5baca85b081b3216c588c885b0a233c16c78ccb05b47cd3416da934905b67cd3816c7a4ca05b5b0d3016c594c805b1cd33fe6c56bcbf9b08a537e6cd9049f9b1d9b3be6c2fecaf9b08671c5559f368d6a176ea3e6c7a4cf79b44cd2de6c7524d79b0bdb25e6c5f6ce79b1fdb29e6c5a6cc79b099b21e6c766cfb9b1c3b2ee6c55ecdb9b1cfb26e6c7d1ceb9b17a72ae6c259ccb9b1f7b22e6c2fecf39b1ec72ce6da934d39b1ce324e6c7d34e39b5ccd28e6c594cc39b1cd320e6c534cfd9b4ecd2f66c5c14dd9b7a4d0e5753b368d9a76cd8b3295b363c5266cd8b8e99fd28d9b1e933d66c2f24b59b42cd3566c534c959b16653966c2d14a59b1c953166c5294160942cd8f499f3363ca63906ae66c7a4cd99b16532666c734ce99b1c432a66c534cc99b7e8d23a651336ca9a78cdb526963362ca668cd8e6992336388670cda9a694336ee9a60cd8e1d903362c767f4d8b4d97d363b366f4d8b5d93d362f8e414cbba6d1d34ae9b170933a6c2224f019474d8e579ed363ede5b4d8bb89ad363a1a4b4d84529cd367eee1e28a9a6c566cc69b1d9b21a6c58ecfa9b7c4d2ea6c72bcda9b1f6f26a6c5dc4ea9b1d0d2aa6cedc43c51654d85a49153617b6794d841d965362d36694d8bcd925361536714d8ee3945362b76614db526905363cba7e4dae4697936167a6e4d9444939361606764d845c959363bb2664d84d091936500e1caebd26c2294b49b169905425a936398a4374a526c79f4e49b08e331265493617320940b126d6c34a899424dbbc689b02f89b1e932e26c58ecd89b0bfb2626c219ce89b718d0a69551363cba644d8fb1911363ac6784d8b299613639a6684dbc4692136ed1a704db02694136cd1a1d48b026d4e34809b478d3fc6c73bcbf1b088937c6c5c249f1b09413bc6c2f04af1b0b7133c6cbdc4f041478da2069ee3629125b8d8b1d9ae3612824b8d8ecd9ce3617827820a9c6c7a4cc71b0a9b21c6c566cfb1b169b2ec6c766cdb1b15fb26c6c2b1ceb1b163b2ac6c219ccb1b14d322c6dc634f31b1cef2cc6c7474d31b1f0924c6c9b9c28b9718d8b84946362cca618d8f14906363d521c94bf46c5994bd1b0b453746c72549d1b088505825da363cba568d85a499a3617b6468d841d9ea362d365a8d8bcd9aa3615364a8d8ee39ca362b76528dae4682cf2c51b0ac539ba50a363a3a7c8d8a9a824b2b91b08833646c52e4991b08b93a46c2e64a91b1d993246c2504891b15d90e575e2363d26588d8bb79a2363fbe488d8e449c2363a92508d85ed982362d36408d8e7d9fc36140e5f0d8a239bc362f4e4f0d8a699dc363a3a570d8b3299c36125a470d8fa29ec363b421f34ad86c52d48d696b0d8ecd92c362b366240b986cb2841171530d8f4998c3617f6430d8f639f43610ce5d0d8e4a9b4364062145ca686c2004ea1b157d2a86c5df4ca1b48852286c7ad4f21b1f410ada564363eb6690db9d8924362d36710d8ee38b282a21b0b493086d10343a91410d8a618288afc1b1e292f06c7a24dc1b0b712706c576cec1b68b104a05583670227468b306c7ffc8c1b1e973d06c50fcb41b38110ada5a8362d521f30a506c7974e41b0bdb2906c50ecc41b169b2106c216cf81b1dc72e06c2e9cd4e96c0d8bb993036978a740d8fb9950362afa2726b206c5c24c1e9440d8a449c3d2f01b60f504a0560363d26680da57a920363a1a700dbefa940361282600d85849003629127ff58f1497fd613526ff58f5493fd628ba77f58e4a95fd62d66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f7d8b3997df63ae66f7d848d93df613d67570bbbec2594aefb2d7333bec78bc8efb08ef3dbed2024b6fb1cc535bec286c96fb56b539bec75cca6fb1f4338d058df6398a437db3e69f5f66c8215aeaebec7ea4dafb0bdf26bec7c34eafb1d0d2abec7b5ccafb093f22bed9ef4f2fb14152cbed5ef4d2fb767d24bec766ce2fb159b28bec7b6cc2fb1fdb20bed0dc4fcfb507d2f3ec2d24dcfb4041273ec260413e1767d8ba4959f63d26667d8433919f63ace7a7dafde969f629a66a7d85b6929f6393a727d8b19949f63d66627d85a1909f614467c7d8b75971f63dd66c7d8b39931f612e6747d8f85951f61656647d848d911f61156787d8ee4961f62aea687d8b29921f61322707d8e2182bd2a0fb159b303ec7f6c80fb09413fdedce3416915fbd8f499bef63d8e4fbd84339def66ba2145cabdec7294175d67bdbd9e91ef639a67bbda9de96ef6398a6bbd847792ef69e7a73bd85328acc2a77b7bf92b5a58ef63d2643bd85ed9f6f63fb65dbd9b509b6f62d364dbd8ecd9d6f62d6655bd8bd39cb02cb7b1ec322dec756cf37b167b2cdec7becd37b0b2724dec7744e37b1d6528dec2b0c13f161bdb55e906f63b367ebda98697af613526ebd8ef693af6169276bd8bed95af6287666bd84cd91af610b67abd8a5396af6174e6330b55ec7f6c957b1ca7395ec569ca57b0b49315eddf74392542bda4049f2f6e97a5cbd9b209b2f6390a4cbdbc1085dbae97b64bd2a5ed09342b5d64bda404872ba897b40bd3c5ec766cb17b1fdb345ec7524917b1f69385ec23a4a17b1c95305ecf5dc28b940bd85fd9fcf63d8e5f3d8e4a9bcf639d2145ca79ec566cee7b1fdb2b9ec7524ce7b4041239ec5c24395d7b3d9fe896cf68a7a6b3d8ecd92cf63fb6733da1b894cf63a92633d8fb490cf6392a7d3d8efd974f63ff66d3d84cd934f610b6753d8ea3954f62b8e653d8e0e851728a7b1e933c9ec2fecb27b086721d05a4f68cea493da5069c4f63b36513d85a4984f61352530ca09ec269cfc7b15a72f1ec2e9cdc7b169b271ec766cec7b085b2b1ec2a6ccc7b1c3b231ec7d1cf47b1ec72d1ec50ecd47b0b49251ec7524e47b09a9291ed1034540d623d8511908f6910a7c3da5e2970f689026c3d9c088cc9a987b09a10f445d0f61446543d8b99990f67ef616eaa21ec558cf07b17c52c1eddbd4d07b1dbf2bee520f63a92703d85ed940f62d36603d8e1d900f6130e7fdd8a2397f763c526fdd8b4693f76163a162cbbeec7dc412c557ddba7699f762c2a47dd8a8a9ef76d83a4bdcadeec2d24d7bb719d0ea452f763d2673dd8fff94f76d81a63ddbc6e90f7612da7ddd8ab697776152e6ddd8ba79377611fe75ddbeb695776d49a65dd857791776a3ba79dd8fb19677612fe69dd8e44927763a9271dda83a858b2a3bb15dd30eed5ad483bb0a6b3f6ec5794bdbb1673376ecdf2c9dbb086f3b6ec2fccadbb16eb336ecd9048dbb16233d6ec288cb5bb1d9b356ec7e0c95bb1e33396ec71eca5bb1653316ec710c85bb0b3f3e6ec5a64b9bb170d366ec743499bb14793a6ec775ca9bb083f326ec2a4489bb38110a985e3763cba58dd8fff9a376eeba48dd858c9c3763e3250dd8467983765c0240dd8fd39fd76d49a5f5d84cd9bd763d1e4f5d857d87512eebb619d2baed0574cebb1c7323aec7eccf6bb2e012daec5e9cd6bb1fa725aec219ce6bb1c6729aec5a6cc6bb099b21aec766cfabb085b2eaec2f6cdabb0afb26aec5a9ceabb159b2aaec75eccabb093b22aec2d24f2bb1d492caed1034e2b9695da020925762ee21e28b8aeda934a2bb461d30aecd904b439415d8fff9f976d49a5e5d8b779b976b0ba4e5d8aee9d97614d6565d8b399997628de465d8b759e9766c825a5d8b119a97614464a5d8ecd9c9763f06525d8f19989762f76425d8e3d9f1762ca65c5d8e219b1762e7e4c5d8b4c9d17628f2545d8bdc991762aa2445d855c9e17678823a08ac2ec7974d0bb1e93242ec7ffce0bb1e7d282ec7d8cc0bb1d63202ec55fcff3b16532fcec7224df3b1cd327cec7524ef3b0bdb2bcec5f6ccf3b169b23cec266cf73b0a9b2dcec55ecd73b1cfb25cec261ce73b144729cec771cc73b17a721cec7decfb3b0b452ecec7d14db3b0b3d26cec534ceb3b0b052acec7ccccb3b162d22cec24b4f33b168d2ccec7684d33b0a6324cec73c477f5719db20689b02a33b5371045c586763826419db5269fa76f93a5e9d8fb19ba764fba4e9d8fd99da765c02569d8e3699a76175a469d8fd39ea7610ce5a9d8e779aa7613364a9d8ecd9ca7615f6529d8b5398a762b36429d8ebd9e872f93b1e932e4ec7ffcd93b15dd264ed5ad4e93b0a6b2a4ec59acc93b15e5224ec59ccf13b09732c4ec2fccd13b16eb244ec206ce13b1623284ec288cc13b1f83204ec78ccfe3b16532f8ec738cde3b1cd3278ec710cee3b1f4d2b8ed2474ce3b173f238ec51bcf63b16ef2d8edd104d63b1699258ec766ce63b163b298ec22ecc63b1c7b218ec219cfa3b14792e8ec534cda3b0a91268ec5944ea3b15512a8ec7cccca3b0bd7228ec78a4f23b1e312c8ec5c24d23b0b510574524763f66711d97009447638da611d8fd39047610ce7e1d84cd978763b366e1d857d938762d4e761d8acd958763af6661dbd0e91876e8821caebd0ed8874b43b0b05350edce84943b374f390ec5764a43b24b704a058876f83a421d84448b8aaf83b1f452e0ec5764e6816c1d8f2e930763d26741d8fff950763a7a641d8b91910762946781d85a99607610ae681d8eff92076d81a701db526940763bde601da6f69007638da7fed85d697fb610da6fed85ce93fb63c7e77ed8fbf95fb68b4a67ed85b191fb63f067bedb47296fb62ca66bed8f3792fb6702273ed8e2194fb6286e63ed8e5f90fb62ca27dedaa76977b615626ded990787dea9bdb59ed3af6c7d8cabdb1f7f32f6c72248bdb1d493cf6cd92c168959ed8aee9a7b614d649ed8b399c7b63cde51ed8b75987b66c8241ed8b119fbb614465eed8ecd9bbb63f064eed8f199dbb62c7656ed8e3d99bb62ca6) (ReplayFast.packedGroup 6 0x7e63aa319798ed5466e638ad19398e3fda7663b3319598e827a1c92b331d568c8cc729113d31c28ccb4c732073531c299c94c716673931c799ca4c7169b3131c266c84c71d9b3e31c70ecb8c70aa73631c5f6c98c75bdd3a31d368c169154638f499918e3ca64463b49e9e18e396658638a599a18e392a486385fd9c18e3ff650638ecd9818e10b640638fed9fe8e2b8e5fa385a49be8e1352145ca7d1c26ecef4717c736d155e8e2bf667a385fd91e8e2d367ba38ecd96e8e3b8e5da2b5d1c2a6c97471f9b39d1c5a6ca747085b31d1c5aec87471fc727915f68e2fa61478aed1c26ecdb4715a727915368e3a9275a3a2068504aab4709a732d1c2e9c8b47169b3cd1c216cb3470a9b34d1c2a9c9347143b38d1c2504a3471d4930d1c5224834708890a095fa8e3cba5ea38f499ba8e29a64ea3b5519da8e2f4e56a3843399a8e3bba46a38b4d9ea8e3b365aa384538e3dad5471e932551c534ce54717a72951c7e9cc54708672151c5a6cf947099b2e51c766cd9470bdb2651c5a9ce947159b2a51c9b04c94746752251c7524f1474e750a095628e169268a385ed9228e107670a38a1d9428e2d3660a38bcd9028e10b67f238ee397c8e2b766f2385d393c8e3cba7723965095c8e80ea6723854991c8e11727b2385fe82cf2b6471fff3591d400c96470b493991c2f6ca64717db3191c7f6c8647083b3e91c5a6cba47099b3691c766c9a47179b3a91c2a6caa470bbb3291c7d1c8a471dc73c91c5e9cb2471d3b3491c51ec924709273891c599ca2470bfb3091c7b1c824715bb3f11c7254bc4709a53711d208c9c4709e53b11c7314ac477a233311c5bbc8c4758230a375e88ec77a5a2385069a88e398a4a23be119c88e844652238af79888eb046166ea111c593cd8457c2384b79708eb0460aaeb611d508c98471d6f3a11d608c3d5d54238fdb9908e175e4423b4119e08ecf9a58238e3290a82d047750336505208e2c9e70238fff9408eaf8609beb011c797480471e933fe1c7b0cbf87087937e1c2ee49f871433151b5df0e39f20ab8abe1d8ef4cf870a0d23e1d830cf7871ff92de1c3014d787728325e1dba0ce787418329e1c2dd4c78748c321e1d570cfb8717a92ee1dd70cdb8769c326e1c71443ead75c38e2882d9aab871e9332e1c7fb48b8714d33ce1c2594b3870ab92dc15a70e2f5249c38a2e9c70ea61a51c385489870e143a41c38e699fb0e8d865ec38a499bb0e39464ec385199db0e3cba56c38adc99b0e3c86268aa361c7ffcf587141b2d61c706cd5870a1b2561c59cce58709732961c75ccc5870b2b2161c22acf987086b2e61c27acd98758c32661c7f0ce9876fd12a61c55d4c9871cf52261c2bd4f18715550b765630e288668c385e191a0a9187142f3861c535ca18727010f575830e38be40c3bea19fd0e12465f438e299bd0e3f2e4f438a7b9dd0e2b265743b55899d0e292647438fc19ed0e38365b4384b99ad0e2d964b43b6c19cd0e2f5253438e2898d0e106e43438f929520afa871e1f36a15750e4c8e1622b6a1c56fc9a871e933aa1d590caa871fed32a1c534c8a8716333ca1c2594b2871cb334a1d43549287095d38a1c7edca287443d30a1d4ef482875b0d3f21c224cbc8776c13721c286c9c8716733b21c75ccd30556438f499990e2f5246438a2e9e90ea61a5a4385489a90e2d664a438e699c90ea77a524384ae9890e40ea4243a86a9f10ee0c25c438b399b10e28564c4385959d10eaf065443849f9910e3a1a444384fa9e10e12a25843844e9a10e1466484384a09c10e3e9a50438e519810e284240438a499fe0e2c365f8385b99be0e3c6a4f8385ef9de0e2a561eb4abc1c2004cf07174923c1c510cf7074a8321c156e0e3cba6b838f6192e0e3fda73838ed494e0edb066383951b82ee2870716233ec1c73d4bb073bed0f755b60e3d264d838ff69d60e3b5255838a699960e10f2458384b282ae2f307381136345660e3a1a093eb4c1d300c93070a6b38c1c246ca30709eb30c1cdf8413cd41838f499fa0e115e5e83ab41820dadd071e932741c5cbced0717d72b41c2594cd071c511e7d51a0e14d67a83848d96a0e29366a8391628577295071f110aba5ca0ef90652838bd498a0e38a242838aa885b5af9071e932e41c7fb4d90717ed2641c534ce90709650b175520e28366483850d9120e2ce678838eb99620e3e16688385e59220e7d960814b841c7ffca1071ff93041c301481070b2f3f81da90417ad5f038fff9bc0ece064f038b9f9dc0e3c1a57039fcd82f5ace0715512381c20742f517b038ecd92c0ab60746b505ef5ac0e180a1ed6a581c536ce6071c7b2981c2fecc6071f312181c2ee4fa071cf90e4a5740e14466d03ba1e9340e7a0616eaba81c7a4caa070b493281c2f6c8a0717db3c81c7f6cb207169b3481c266c92071d9b3881c2a6ca2070a5b3081c2eec82071f473f01c5e9cbc071d3b3701c2fec9c071ec73b01c2ae4ac071c953301c25948c071cf93d01c23e4b40714d33501c7fb4940742cd3901c5ea4a4071e513101c2504840715353e01c522417415c03afa887732d807778d04f85300e9dfa740385ef9500e3a1a6403849f9100ee7fa780385529600ec00668038ecd9200e3fb6700385a49400e2ee20baeb001c7a4c80070bfb3ffec219cbffb14d337fec58cc9ffb530d3bfec7254affb1ded33fec59948ffb0abf3dfec23bcb7fb1cc535fed4ef497fb1c4331585cff63cba53fd8e6998ff63d4a43fd8ff69f7f6a77a5dfd8e629b7f611de4dfd85d79d7f62ee255fd9b20997f6169245fd8ecd9e7f617b659fd841d9a7f6167649fd8b4d9c7f62f3651fd8bd4987f6153641fd8ee39fbf62b765efdbe689bbf6110633f2a77ed75f4edfb1e292b7ec70eccdfb163b237ec24ecf5fb169b2d7ec766cd5fb085b257ec2f6ce5fb15fb297ec719cc5fb0b49217ec2f7cf9fb1d0d2e7ec24fcd9fb78fd267ec734ce9fb53bd2a7ec7314c9fb08ef227ecd904175d78fd8f49963f629a668fd8b19923f6eefa70fd8e4a943f6857a60fd8a0d903f61436)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db2839c20ecc0e7099b2039c5e6cff6717872fd9c599cdf6715bb27d9da8ccef670b3d2bd9c2bf4cf670bfd045c51ece3d267bb3a2e996ece3a926bb385ed92ece2fb673b38fed94ece107663b38b4d90ece13367db38ecd976ce2f366db3854d936ce14b675b38ead956ce3df665b38f83916ce288e79b38fa3966ce2f4e69b38e9d926ce390e71b38bc3946ce2cce61b38a6d906ce3d0e7eb38add97ace160e6eb384a093ace29a676b38e6995acef56666b38e2f91ace177e44b2bd59c7ffcb56716833559c7a0c95671eff3959d8ef4a56771333159c2834856714b53e59c54d4b9671fc33659d5a4c996709eb3a59c2634a9671d733259c7eac2d5944b38b279e2ce3cba58b38fff9a2ce866648b3844f9c2ce3fda50b3b1de982cee26640b385069fcce296a5f338a9a9bcceeea64f338f869dcce3a1a5733ab4999cce167a47338fab9ecce143e5b3384c69acce3cfa4b3386029ccce2d5a53338bd598cce67621faaa199c7974fa671fff2e99d08ccda6771332699c50fcea6714ad2a99c51fcca671f712299c5074f2676a332c99c2cf4d2670b352499c7c74125971338f2e944ce3d8661338ff6904cec77a7e33b919978ce2f526e338fb8938cead267633859a958ce3d426633859e918ce3e627a339824968cef2a6148cb519cc124946714630ba65c8ce3d8652338aa8988ce38a2148ca119c7ffcf86714b52e19c54d4d86756932619c24b4e867098d2a19c7dc4c867141d2219c5ab4f06717a92c19c5eacd0671fab2419c59cce0671d732819c246cc06709eb2019c594cffa75dd32fe9c7ffcdfa71c6527e9d9f4cefa70b2f2be9c7fe4a7a567d38f2e91f4edce27bd3bba996f4e3e1a6bd3859e92f4e2fa273d38fec82e82a7a71fff31e9c2cbc87a720a13ee9c2834be055dd3a6e987592dba71ed5059e5374e3cba75d38f8e9574eeea665d3a46982cf28ba71e5d3ce9c7a4cb3a71fff34e9c522493a71c8938e9c2504a3a75cf530e9c2a6c83a71e9b3f69c566cbda765753769c534c9da7169b3b69c266cada71d9b3369c2f6c8da716bb3d69c201cb5a709073569c2b1c95a70a673969c27eca5a70b493169c759485a717713e69c26a4b9a750d33669c51fc99a714ad3a69c50fca9a748d33269c2cf489a708833c69c52e4b1a7087d3469c71f4146548d384ec8af02e1a70935059e5434e28ba60d394e89034e105a7f53bea997d4e3a1a5b52b7a9c248c9ea7152305895dd4e3cba5753982499d4e2cea47538ade9ed4e137a6030ada9dcd4cd6a7304925a9c220c2ce973538f2e94d4e167a63538fea90d4e16061674bea9c56bcbaa714ad0bd75b54e2cfe4d538a56858faeaa7151f2aa9c52b4283d65538e1f9154e295a1c7ebca9c590c510d59538f499a54e39665152a4a9c57ece2a733c105fd5454e3d266153a3c99054e3a927e5385ed9794e3fb66e538b4d9394e3b367653854d9594e130e66538a239194e29b67a5385fd9694e3d0e6a538f639294e128272538e4a9494e12ca62538b599094e2c5a7c5384969714e2d1a6c538f509314e2a6a7453b2299514e3bda145cb229c7ffc88a71ec33c29c7bfcb0a715ff3429c7a5c90a715773829c7d3ca0a7089f3029c5d7c80a70b2f3fc9c50fcbf271ff937c9cf4249f270bd73bc9c7cc4af271cb133c9c2944111947938fff9ee4e29125b9384a09ae4e15364b93b2ba9ce4e2d365393bac998e4e17b6439385639f64e105a5d9385a49b64e13524d938a2e826faeb271e932ac9d5a4ccb27169b22c9c2f6cf32715fb2cc9c7524d3271c9524c9c5224e32716b328c9c2504c3271e9b20c9c2e6cfd2765752f49c266cdd27179b2749c711ced271d871ffd55a4e1536669384c391a4e288e7a9384a096a4e2d1a6a938a44878b295271dc73949c5f1ca5271fc73149c5a6c85271d9b3e49c216cb9270bdb3649c58ec99271f9b28865d24e3ee654938a2189c9ac92709412249d03d4d74578938ed285112b127088b3449c25cc3be54893ad919c24e4fba5093be099824e1302409385b89fc4e16925f1385ed9bc4e2fb64f138fed9dc4e287657138b4d99c4e133647138ecd9ec4e10b65b138ead9ac4e3e8e4b138ee39cc4e2f4e53138e9d98c4e2cce43138a6d9f44e17f65d138f439b44e3d8e4d1385d39d44e392a5513b1de9944e9c2645138f499e44e3ca65913aa319a44e15c6491384b29c44ea61a5113a5fa9844e3b5241138bf69f84edc265e138fe887cc2dc271ec30a465384e3cba76138f499584e29a666138ff69184e2f527a1397f59684e94266a13a90982cf2942715a33909ca44414655213a1669884e13c64213a5fa8bfeaf8271e932e09d858cd82778132609c794ce82754632a09c2b8cc82761bd2209c5dc4b1457813bdb19604ed5c668138f499204edfc6701393609404e391260138ecd9004e298e7fe38f6397f8e10ce2506b7f1d478c9fc745e33bf1c7fb4f7c557e384a099f8e28ba47e3904882a6af7c77de32df1c5224d7c73f1125f1c740ce7c7776329f1c5174c7c7179b21f1c731c11397de384a09778e15366de38fcd9378e2d3675e3842d9578e2d7665e384d390e8a8bc71e933cf1dfa8cb3c714d334f1c7dc493c717a738f1d81d4169151e38f499878e2ee241e385a49fb8e17b65ee38bed9bb8e2d364ee384cd9db8e2af656e38bd399b8e3ef646e38b829eb8e29a65ae385d187a12d5c71e932571c7524e5c70bdb2971c7f6cc5c7143b2171c5a6cf9c71d9b2e71c216cd9c70a9b2671c261ce9c714472a71c7d1cc9c717a72271c7b1cf1c70ba72c71c2504d1c714d32471c7fb4e1c7145d2871c2274c1c709e32071dbd8cfec71c932fb1c768c2d196f6384f193d8e166a1e2cbbb1c2e6caec715bb33b1c25048ec70bd9045c5ed8e3cba5b63859e9ad8ed5464b638ee39cd8e178e53638be398d8e3f8e43638ff69f58e2d365d6384cd9b58e3b364d63842d9d58e17b6556385639958e118e45638b1d9e58e3f36596385a49a58ea47a1d48a4b1c2b74e2c71c3f28b1d8e042fad61638f2e9058e3bba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d30d5d5ba483571f993f55c76e4bd5708830b3e5baae3cba4eab855c9daae17a256ab84c099aae851a46ab8a9a9eaae3aa25aab8ef19aaae145a4aab859e9caae389a52ab8b3a98aae177a42ab84de87ee2f9571e932e55c5a34d957483d2655de4ace9571c1d2a55c28b4c9571c952255c794cf15709352c55c29943fc568ab8f46922aeee567f2ab855c7994a1574b093055c72548157792b0a2e5fcae38be4f2aaf95decf4de5715ed225e53cae2b7e632abb95c7a4cae572b093395c79948e574b093d95c97bcb6577ba13595c72549657145d3995c794ca6576d2b3c9558caed396432b85929f4ae282a5d2b8f0f9d4aada5709412695c53c4ec55752b85d9954aeb256652bbc95914ae2d4a5fbcbc95da7d43d25592b8f499a4aedf96492ba0159c4ae29a6512bafde984ae2c66412b8b8e9f8ae16da5e2bb9159b8ae4bde4e2b84a09d8ae13aa562b8ea6998aef456462b84528798af4571e5d2d15c7774d45715bd2515c22d42ce9722b849f948ae3cba622ba415908ae38867c2b8b11970ae2dd66c2b8f75930ae2ce6742b84b9950ae1136642b85e9910ae3946782bb3b0960ae3a9a682b8f3e9b74a905716533815da124a057095d3015d6a2c3c5d402b8f499ff2e10665fcb8e1985532df971cf127e5c53c4ef970b052be5c2504cf970b0923e5c7b0cf79716a52de5dee84d79765c125e5d7ef4e797171d29e5c5744c7971ea121e5c5a84fb97164d2ee5c59d4db97154526e5ce5c4eb97081324d65572e3cba65cb84ea9172e3f6a79cb8f6a9672eeec60b3cb4e5c7a4c93977b3d38e5c7254a39744bd30e5c299483971e653f65c7f4cbd9717053765c2ae49d9746cb3b65c7a14175d56cbb01199b2e7fae1d50a365d808cf59754ed32b856b2e17926acb849492b2e176668cab965c24c4a5974f050f1858b2e3cba42cb84de9f32e10fa14b8ae65cff3c3d016ccb85a49332e2fb674cb8fed9532e133664cb8ecd9132e3a7678cb8f639632ed18217a8b465c2a94e19548cb858682ac2e19748932865dc24cc197794b2065ddd2c4fb97f4ba7a597d2e3fbe6f4b8a5687efa9e97172d165b5dd2ece96574ba6a585aface971f7123a5c77b4f6970b492da5c2f6cd6971fdb25a5c5a6ce6971d9b29a5c7d1cc6971ec721a5d0b34a6197d4b8f3a9752e38ea6d4b8ede87f529a971d2d055f5d52e3afe554b8e96871faca97147722a5c74b414ed794b8fa69652e9526694bb4b99252e9c16714b8a449452e3912614bafc59052ee0967e4b8e4a9792e4fba6e4b8f499392e8896764b85b89592e1692664b8bed9192e3fb67a4b84cd9692e3b366a4b8e9d9292e3d8e724ba6259492eb896624b8ff69092e29a67c4b8e5996e2ab897145d3625c50b4b7154c4b8f499d12e9516544baf059912e396614d2a225c7a4cf09759532c25d1eccd09714d32425c7fb4ace5704b85fd9412e92a6604b8ecd9012e16e27f8b8fed82d22bf17168737c5c7a1c9f17169b3bc5c766caf170a9b33c5c70ec8f171fdb3dc5d103416915b8bb0609ae2eeb164b8b8f499ce2e29a6538ba3d998e2e3fda438b85b89f62e16925d8b8bed9b62e13364d8b8e9d9f7caeb171e932ac5c794ccb17096522c5d654cf3170b712cc5c2d24d3170bdb24c5c7f6ce317083b28c5c5a6cc3171d9b20c5c5e6cfd1714bb2f45c261cdd1714472745d4c34ed1715bb2b45cc01ccd1709352345c2ed4f5170839045c56a2e2ca66a8b9ea69128295171e933945dcc2ca5171e533145c2594851759533e45c2dc4b9170b493645c2f6c991717db3a45c7f6ca917169b3245c266c89171d9b3c45c756cb1170bbb3445c51ec911709273845c536ca1170ab93045dbc2c8117530d3f85c76a4be1717ed30115bc2e3ffe4f0b8f7f9dc2e2bfe570b8f4b99c2e2aee470b8fa79ec2e113e5b0b8baf9ac2e287e4b0bb1b982cbae6171e932985c7ffcc61714d32185d1eccfa170b712e85c2d24da1717db2685c7f6cea17083b2a85c266cca171d9b2285c5e6cf2171d3b2c85c5e1cd21716672485c7a1ce21715bb2885d782cc217143f2085db5ccfc1714ad0a3f5782ec77a6e0b8ff68981a9c171d493b05c2f6cac1717db3305c7f6c8c17083b3d05c5a6cb417099b3505c766c9417179b3905c2a6ca4170a5b3105c756c84171f073e05c261cb81714473605c2a9c98171d3b3a05c501ca8171c873205c5e1c881714a73c05c599cb0170bfb3405c7a1c90171ec73805c56eca0170b073005c7254801709a53ff9c9f74bfe763bd37f9c28349fe75df33bf9d2fccafe71e9333f9c794c8fe716b33df9d4c34b7e7162d35f9c77b42d194bf38f499cfce29a653f3a3d998fce3fda43f385b89f7ce3ca217a8aef9c7974dbe71e9326f9c7b0cebe715632af9c72cccbe714d322f9c734cf3e71fed2cf9c5174d3e70a1d24f9c2f34e3e71fcd28f9d9bccc3e70b7120f9c5ea4fde709512f79c7e44dde71dc12779c5234ede716752b79ddd4cd14166f384a091bce82e67af38f2e96bcea6e66af3baa992bcecaa672f3b6a994bce9ee662f38b5490bceef667cf38f2e973ce3d866cf38eee933ce609274f3bca9953ce3fc664f38a46913ce38ca78f3afb9963ce3ff268f3ae81923ce118670f395a8943ce3e8660f38b29903ce38be7f738b279a122bee7092f37b9c52b4145d4f738f2e9ddce2f525773b9b999dce3bba47738ff19edce38ca5b7384a29adce17424b738e9885f42e6e777b30f2e54dce3ee248f0b1b9c7fe486e73d093eb9c2f5cbae71f912f095b5ce3cba4d738f499d5ce29a65573a3d9995ce283a45738bd49e5ced46659738ae089a2ad2e717a724b9d73d4e2e7169b28b9c5224c2e70bdb0ea4505ce3fda7e73ac39979ceace66e738ea4939ce2fb67673ba18919caace714893339c50b4afc546738f2e9e9ce17b65a738bed9a9ce10764a73b1de9c9ce2d36527384cd989ce2f3642738e869f1ce15365c738a039b1ce160e4c7384a09d1ce2a6a5473bba9991ce167a44738fea9e1ce15fa1674ac39c7974d0e71f712439c2d24e0e7) (ReplayFast.packedGroup 6 0x74bbb19d952ee2d2a64bb8f4a912ee2b2a78bb846f962ee2e0268bb8bcf922ee2cbe70bb8f57942ee3ade60bb8a56902ee6c827f3b9e2097cee3d6a6f3b8ecd93cee910a773b8b1d95cee1176673b85a191cee3c527b3bb29d96cee3f526b3b853292cee12be733ba3ed94cee4f6e142eb19dde8ec86771d9b3e9dc58ecba7708bb369dc78a49a77653b3a9ddfd2caa777bd505ef594ee3cba453b8f849e4ee163a593b8ea49a4ee907a493b85ed9c4ee2d36513b8503984ee130e413b8a239f8ee154e5e3b8b469b8ee145a4e3b8efe9d8eecc76563b8f5087cd2cc770ae9231dc8844b1557a3b8acd968ee3fb66a3b85a4928ee3a92723bb61d948eefe96623b8a44908ee39127c3b84a0970ee11e21caeb61ddef54c6f94c3b8f869d0eee5ea543b9c0d990eec172443b8ecd9e0ee2b36583b8fed9a0eec482483bafd89c0ee3eb6503b9fbb8c6c2c0770a77201dd952cffb75e75044957f6e177e43dab7edc79749fb709bb3bedc5f1cafb7782133edd234ceba147db8b6c9ef6e3a725bdb98e09af6e3b364bdb84bd9cf6e17f653db8f7c98f6e2d721c94a1edd236cfbb73eb12eedc766cdbb7159b26edc7b6cebb71ddb2aedc7f6ccbb71c0722edc781cf3b71d072cedc2d24d3b71d4924edd476ccdb571db8e9690602a3b714f130edd0dc483b709413f6dc78a4bdb715a1376dc70ec9db71c753b6dc5a6cadb7164d281859b6ec5b646dbb66d9eb6e12825adb84f89ab6e16124adb8f149cb6e7ce252db8e429e082c5b76cdb216dc7974f9b709412e6dc5684fa956cdb84c09336e2f8274db9b5b9536e38ea64db845a9136e3e1278db8e449636e881a68dbb4b08b0da91b70a0d386dc7434a1b71f0d306dd85ac81b70b493fadc7524beb76b5b37adc7c249eb714893badc78a4aeb7163b33adc766c8eb7159b27c65ed6e3d265b5b8e0e94302d6b76c9b25addde6ce6b7765b29add65c4c6b76e5b21add2284fab71e932eadde16cdab71f6926adc2c24eab77b3d2aadd12f4cab71c9522adc50ccf2b715fb2cadc77ecd2b7169b24adc266ce2b70a9b28adc256cc2b716db20adc2504fcb765712f2dc2f0428f16e5b8b849396e38ca2e94bb2dc5054acb708a5332dd516c8cb7785b3d2dc23a4b4b70b09352dd7e6c94b7169b392dc2a6ca4b71c3b312dc250484b70bc13e2dde084b8b71d9b362dc2fec98b70b473a2dc7b1cfbe9545b8b849916e2db2445bab10878a2f0b71e292c2dc70ecd0b70a3b242dc5a6ce0b7099b282dc2b6cc0b715db202dc27c4ff3709810f4457e6e2a8e6f9b8563902aa9f371c4305e95de6e29e2579bbccd99e6e1612479bba4d9ee6e12825b9b8b269ae6e15364b9b8f4d9ce6e3f36539b8b4d98e6e1336439b842d9f66e2d765d9b84839b66e2c0e4d9b8fe39d66e3cba559ba4699966e167a459b845a92d4af3371e292ccdc70ecd3370a3b24cdc58ece337093b28cdc5a6cc337099b20cdc766cfd37085b2f4dc5aecdd3715fb274dc2b1ced3715db2b4dc79eccd3708c7234dc566cf53726c12d4dc719cd5370941254dd30f4e5370aa1294dd0a6cc53722890e4a50a6e3d267c9b84b29726ea2d67380b64dd7dac99371415324d5d26e11d2549bb1da90dc2c93708a5224dc5a94f13747eb2c4dc53c4d1374d1b244dd026ce1371e29284dd0dc4c1371d9b2fde5026e3cba7f1b8e1d97c6e2c766f1b8f1d93c6e2d36771b8ecd95c6e2f36671b848391c6e170e7b1b845396c6e2b366b1b8ac392c6e2f8e731b84a094c6e3d1a631b8ad090c6eab967d1b8b3a9746e3c9a6d1b8ade8798a9a371e933a8dc7274aa37164d328dd886c8a371e293c8dc70ecb2370a3b348dc58ec9237093b388dc5a6ca237099b308dc766c8237085b3f0dc241cbc371727370dc5a9c9c3715673b0dc566cac3726c1330dc719c8c3709413d0dc534cb43715a1350ddbfac94371675390dc7acca437397104095886e3cba421b8b849f06e16125c1ba1b89b06e12824c1b8ecd9d06e1536541b8f4d9906e3e4e441b8eb39e06ef742581b8b4d9a06e1336481b84839c06e2d4e501bb7f59806e3d66401b84099ffae3bfa5feb9cb8859d2dfd71e5d27f5c7b0cefd716c32bf5ce5c4cfd715fd0b3a51fae3cba7beb8f6196faeddd66bebbc9592fae2a8e73eb8ea394fae168e63eb8ba390fae2d367deb84cd977ae3b366deb8bcd937ae387675eb85dd957ae140e65eb8a83917ae3db679eb8aad967ae14f669eb8e93927ae3c5271eb855c947ae13e261ebb2b8907ae16127eeb85e097bae2f8258eab775c79749dd71ec33b75d43acadd708e93375c2c248dd75fbd3d75c5174b5d71d9b3575c2b1c95d716c73975c566ca5d71e073175c741c85d7169b3e75c266cb9d709413675c2eec99d7147b3a75c249ca9d709c13275c2f0489d717c13c75c2ae4b1d71fb93475c750c91d71ddd3875c26f4945550eb8f14983ae387640eb8b4d9fdae15b66c02afb5d65c4ded7536b27b5c7254eed715fb2bb5c2fecced7169b23b5c766cf6d70a9b2db5c70ecd6d71e2925b5c2c24e6d7738d04a054dae3ed2636b8f1490dae38767d6b851d975ae3c766d6b8b4d935ae1336756b8bcd955ae3cb6656b8563915ae3c4e796b8463965ae3f76696b855c925aea2d6716bab6585172a2d757f50f49585ae17b6416b8bed9f9ae3fb65e6b841d9b9ae2d364e6b84cd9d9ae3b36566b8bcd999ae1536466b8ead9e9ae38765a6b8b9d9a9ae17764a6b8abd9c9ae39f6526b8503989ae130e426b8a239f1ae3b8e5c6b85939b1ae154e4c6b8bd39d1ae12ce546b84ad991ae2db6446b8a3d9e1ae3ef6586b8bc39a1ae3a8e486b84139c1ae124e506b8a53981ae17f6406b8f639feae2b765fab85839beae3c524fababd59deae2c9e68aaabd5c7974cf571e9323d5c7c24f7570b1d2dd5c5174d7577cab25d5d7cace75715ed29d5dbe04c75714d321d5d4dd4fb576eab2ed5c97bcdb57094126d5c53c4eb5709d52ad5da6accb570b3d22d5c7e64f35771ab2cd5c56f4297169ab9cb8926ae126a1674b8d5c7974a357))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2d29de5d89e86e256278fb8878a2cc4f140b2313cff9cf44f1f732d13c5d0cd44f1deb05115289e2c0a72278a828755aa44f1f0b3113c522c844f16733e13c75ccb84f16eb3613c79accee14c2784009d09e2a6254278f189909e38420ad0a213cc5043929782785f487622b04f526104a05a09e174a1444a413c766ce04f159b3d605409e38ca1544b013c7f6c804f1d072a635ff1e3d265fc78b1d9bf1e3d8e4fc784339df1e3c5257c7905585172cf8f144523e3dad84e7697bc7844996f1e29266bc78f9e92f1ecec273c78f1987f0aa78f0ad504ba58f1e129a43c78be685522fb8f1e5d2ee3c566cdb8f09bb26e3c741ceb8f17c72ae3c2cf4cb8f36b722e3c2c0cf38f1e752ce3c74d4d38f17fd24e3c2504e38f1fc10f9c5471e386e61c7af639071e9d8e7ec78ef29e51abd8f0b893763c57943f114ec784859db1e3a1656c7858599b1e2ce646c78eb99eb1e16e65ac785359ab1e13d64ac78a959750ae58f16c5266354b1ed48e1e92b163c5414858f5acb2ddd5f31e3c525cc7858482502d98f1d3504a05331e40ea74c7a0a28d472a98f71473263c2d24898f1d493c63c7dc4a3b558c78f499a31e2c7648c78f639c31e10ce50c794e89831e14ba40c78af69fd1e3bda7246afa3dc51cf68d6f478fff93d1e2b9a77478f6695d1e1266151cb3a3c7d8c8e8f08350ae65ed1e6cae5b4797cb9ad1ec28e4b4785a49cd1e3a9253478ecd98d1e2c7643478f639f51e53a25d47852e9b51e13524d478474878a2ea8f09352aa3c54d4ca8f0b3d22a3c5754128179478ff29651e41f66947848d9251e46aa5e30b8a3c2784a28f081104a05851e2f8e41478ad39fe1afc8f1e932f23c771cdc8f17c72723c5a6cec8f1d9b2b23c2b1ccc8f163b2323c219cf48f29d12d23c2974d48f17ed2523c2fb4e48f35d10f145491e3ffe6247a0c09091e3d467c47adc39711e46fa6c478b119311e143674478aaa8d42aa88f1e590f405911e14a644478acb9e11e16ee584790c59a11e6c0e32a8a423c5b84e08f17e104a05411e76f63ca6b023c7724808f1c7116c65fe1e3cba5f87bdc39be1ec5ea4f878b499de1e3cea578784ba99e1e3bfa47878a3e82cf2f70f33a70f2e56e1e11266b878a4992e1e3ec630aab9c3c2cf4a70f15a30a6958e1e2e9243878a0f9f61e2b6e5d87848b87722db0f3cf1243a5361ecb0e75878f079561e115a1fbeb2c3c74b48b0f1cad04875e61e29c61712acc3c29c43d01698785f49261e7f120848b8c3c7974a30f1dd930c3c5764830f524d059e5fa1e3cba5e878acc9ba1e3b3259caa743c7dcced0f17731fc455a1ebfb66687ab8391a1e141a7a879f5896a1e3b366a878acd92a1e3fb6728785a494a1e3a926287b24390a1e282a7c878fb49721e910e6c878f149321e121a74878f069521e7ce21ddeb243d621c890f1c953c43cfddcbb415887afd89a21e65e20bdea443c5054e10f1f692843c78a4c10f1c3b2043cf9c4fe0f169b2f83c7d6cde0f62412783c2b5cee0f160d0b6b55c1e17666707b7039d01a8e0f1e5d3d83c778cb60f1eb33583c57f412594b078b9685afae60f163f2983c5cb42efd63078e1f90c1e2e5a1d7ebe83c2004ba0f16953683c7a549a0f0bef3a83c237caa0f179f3283c7ad48a0f48853c83c58acb20f092b3483c54ac920f16733883c75cca20f0b733083c246c820f09eb3f03c586ca9815e07a8b587252dc0f0baf2703c73c4ec0f0b492b03c2f6ccc0f1fdb2303c5a6cf40f1d9b2d03c70ecd40f1e292503df01ce40f09ed2903c2294be5562078f779081e711e1d7ebe03d7ef4b80f1ca5225e5b01e180a4c0795b090432e80f08012a03c7edcc80f45fb2203c7b74f00f09dd2c03c248cd00f15232403c748ce00f1c532803c7e5cc00f163f2003c59fcfff76d532ffdc744cdff7141b27fdc706ceff7161b2bfdc59cccff7097323fdc2dccf7f70a732dfdc26acd7f7152b25fdd57ece7f7083729fdd6eecc7f714bf21fdc5154fbf7084d2efdc7ad4dbf71db526fdc7884ebf70b410f40557ee180a65fbb61e9f2028bf742bb3cfdc593cb3f76c7b34fdc7fe493f7080538fdc3014a3f70be530fdc7d9483f70ae53f7ddf1ecbdf71e1f377dc2f7c9df740fb3b7dda5ccadf754e5337dd6eec8df77ebb3d7dc5a6cb5f71f5b357dc2f6c95f716bb397dc21eca5f71547317dc2b1c85f70b493e7dc7524b9f77b5b367dc7c2499f714893a7dc78a4a9f7163b327dc766c89f7159b3c7dc2504b1f708f1347dc270491f70bc1387dc2f3ca1f716a5307dcd8043a7140fbbfa59fdee9ef65f7babbd9bdeeb7761ed6a7bdc5cbceef748a10e3755dee8ef60abeb3bdc2d8c6a99477b85d79edeefaf65b7ba5bd9adee914209e6a5bdd75ece6f71fa929bdc78a4c6f7163b21bdc766ce8817d7ba450854babaf7174936bdd5f049af71dc93abdd95ecaaf7388f22f2595ee1002457b8a0d9e5ee3836597b8b0d9a5ee2ce6497b84b99c5ee16e6517b8f45985ee2de6417b8a959f9ee7f8e5e7ba33d9b9ee3ec24e7b85a09d9ee3a82567b8554999ee3eda093ea33dc2004f4f70a212d3dc50d4d4f71621253dc7ad4e4f73967293dc5154b931627b8510909ee2c420a44be3dc50bcb8f748a10f575b1ee10024c7b8f0f9d1ee8776547bbfa5991eeb606447b8b4a9e1ee3d2a587b846f9a1ee2f3e487b8b2f9c1ee12be507b8f5a981ee8302407b8b159feee2a565fbb8b119beee2ce64fbb85b99deee123657bb8b0d99eee292647bb84499eeee15a66dc0adddc5c34d7773eb125ddd82e4e777381b29ddce3c4d61963bb8e2194ef287777ebb3eddc5a6cbb770bdb36ddc2d249b771d493addc7c24ab77148932ddc78a48b77163b3cddc766cb377159b34ddc2504937708f138ddc7abca3775b0330ddc2f7c837714ad055f5faee38765ebb8b9d9baeeca761e28a75dc7c24ed7714892b5dc78a4cd771c3b235dc58ecf577169b2d5dc766cd5770bdb255dc566ce5770b49295dc2504c57708f1055750aee13ca7cbb8e62972ee2c9e6cbb8f0f932ee1002) (ReplayFast.packedGroup 6 0x65d78b079175ecaae79d793649675ee58e63bab4ebd409493af1c4338ebc55cca3af321730ebd2f1483af1d733f6bc5d0cc1a95ed7a3cb9bb5edcae4ed7aa6b9db5e3f6e56d78b0799b5e382246d7a06a9eb5e14da5ad7b1339ab5eca4e4ad7abd19cb5ed14652d7aef198b5eb59642d78ea49f35e3b365cd78f149b35e168e4cd78f639d35e161243e6aa6bc7edcc9af6957226bd0354f1af73572c6bd6434d1af7757246bc7eb4e1af1dad286bc2afcc1af16bf206bc5154feaf3fc72fabc7ad4deaf26c927abc20d4642d7757b29395d5eaf466757a7d191d5ebbc67b578ecd96d5e11766b5784bd92d5e10ce4356b9abc5314a6af0baf31abd495c11dd4357b2ab9f55e38865d57bbf39b55e3c5e4d57a4159d55e66225557b8d390a5acaaf162322abd4094f2af16eb2cabcf234852d69578bd09255e3b6a71578a2a9455e38aa61578b629055ec77659c4bf2bc7eb4bcaf2ca123335b95e2c564e5784959d95e910a56578b399995e3ae6465785359e95e12365a5784f59a95e2c464a578a219c95e38865868a92bd315cc4af1db5212bc5e84f8af15612e2bc7184d8af3a2322f25315e28aa7457852a9515e157e64578fd69115e10c67857bfcb9615e7d226857854d9215e3f3670578b4d9415e10b6605784d39015e3f8e39a0bfcbd9e5cbf2f16bf37cbdde5c9f2f316122f25de5e1002579793649732acf2f15e32bda51e5e3ff27b9785f296e5e13ca6b97b24b92e5e3f6e7397accb94e5e2c566397849590e5e2a567d978b399765e3ae66d9785b99365e14d67597848d9565e13d665978b0d9165e11267997ad4b9a25ab32f429734cbc29cc932f157338cbc5dcca32f167330cbc75cc832f1f733f4bc7cacbd2f16eb374bc506c9d2f1d1b3b4bc55acad2f0893334bdca5c8d2f1c553d4bc5774b52f157d354bc758c952f70d50fe15ca5e3b6a52978f5a98a5e2efa7fe6a14bc2004f92f26c92e4bc76d4d92f15b5264bc7154e92f0a552a4bcbd543d0164978f179125e2c1e78978e089625e9b820baeb44bdef1c2bb94897ad6595a1ae12f7517284bd6434c12f7417204bc2744fe2f1e652f8bc7cc4de2f4717278bc766cee2f09bb2b8bc5f1cce2f4017210b51c5e11767b1784bd96c5e17f66b17843392c5eefce73178e4a94c5e153663178fcd90c5e13727d178b4d9745e10b66d178b5d9345e3f8e5570ba8bd6434aa2f7417328bc78a48a2f0aa53c8bc7144b22f1f31348bc7b44922f4217388bc766ca22f0b3b308bc5eec822f1c7b3f0bc2fecbc2f1527370bc219c9c2f6ea73b0bd2c0cac2f1c95330bc2a6c8c2f5de33d0bc7a64b42f77c3350bd570c942f169b390bc7eb4a42f0a6d310bc2b6c6c6d42178acd9f05e13765c178be39b05e12824c178f4c955c2e82f1e5d2a0bc70ecc82f163b220bc5a6cf02f1d9b2c0bc5aecd02f17c7240bcb284e02f5571280bc22e4c02f09991cd75005e59425e00bff3c9b24bfcf1cb537f3c5dcc9fcf74930e7a5df9ef5ce57e784b299f9e392a47e785529ef9e3c525be784e89af9e96124be785749cf9e3e6253e7b39398f9e3d722a88a1f3df7d412817de7afde878a2bbcf165136f3c52c49bcf09d13af3c75d4abcf1e2932f3c2a948bcf17ed3cf3c5ea4b3cf165d34f3c203493cf17f538f3c250ca3cf0a4d0bea5879e3cba41e78f499fb9e101a5ee78ffa9bb9e17da4ee7a9639db9e3b7a56e78a6999b9e167a46e784b28e5c2f5cf1e932d73c534cd5cf7ba12573c5a94e5cf1e652973dba9c3c5162e7a420878a285cf590d32205f39eb5965706ae73c7974d9cf7dc72673c220ce9cf0a7d04ba5539e3b3664e79f589139e179278e7bc339aa9ab1cf1c433473d989c2ca548e785f99c39e3fe650e78a059839e450e40e78b399fd9e3ae65f678fb99bd9e14d62e46a7b3d6d9ceecf48852bb3c288ccecf15b523b3c27acf6cf177d1a0d56d9eeeca6b678ebe8ac2a96cf16c539b3df59ca6cf15dd31b3c55f486cf174337335f59e12ba5d678f9e9b59e29864d678f1982c4aeacf45670a735559eec4e0b48b2b3c2094f68d4567ad6597f6af2cf1d9b2cb3c566ceccd696784339259eec6271678ecd9459e2fc261678b708ab5282cf085104a05f99e2cba5e67a96382972dccf16532733c2b4c162576678e709599e3bc20940b333daa9c3c51466785499e99ef8ce1692ad33c7dc4f98d6a678f2e9299e3d2672678b719499e13c67386b133c566c84cf7ac127d15f19e3cba5c678f499b19e2f464c678ed19d19e167a546785718534ac8cf08092cc35119ea4c23e90bc33cbe5cb0cf61473433c766c90cf0bfb3833c531ca0cf1ec73033ca74480cf0a5d3fd3c2ea4bf4f1d1d2f035be9e154a1c94a7d3dc354384577a78e6b95e9e3e1a1f9eb3d3dce9c8f4f1c953dd3c7a4cb74f1ea535d3c2ea477e54ba7984885972e74f1e9329d3c57ecc74f1ffb21d3c5a6cfb4f085b2ed3c5e9cdb4f15c726d3c534ceb4f1fed0b2e5569e17820940b2d3dc61c117145a784779e69e38ca1e2eacd3c2f94d34f32a924d3cd81c144571a785f29469e655261a78a459069eda4e7ea78eb997a9e3cd63e86b753c71449d4f4b033b53c7cc4ad4f1e993fe059a9e13766e26a353c7b64f54f09d920c356a9e4b2e14d6b553d2b043d254aa7b9388e06ae54f1ff92953c3014c54f1c8f2153cc21cf94f15572e53c2a94d94f1c512653dec0c137574a78f619529e137664a785138b76a894f163b3c53c25ecb14f1e293453c7994914f09d10afc5c29e288650a7844c87af2c14f099b2053c7deca9d97f27b4b98b802be4f1e5d3793c26ec9e4f17c73b93dd7443a7157278ff885362ce4f590d2393c21443e617b27bfe396c9e3cca7ba0b593c75ec964f08fb3993c5c142d0953278e1c98c9ef6e2432784009f49e38725d279b459511ada4f1f0b2693d489cea4f16732a93c510cd58165278e1d9149e2c7679278b4d9649e3b367e26b493da5741691492784009c49e2e9251278e049849e14d272caa093c7414d04d7e278b5d9789e134e6e278be393c8a9c4f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54cf8bdf9933e9a9e44cf852f9e33ec69e58cf8eab9a33e3fae48cf846b9c33e2aae50cfbcfb9833e9f4640cfabd19fd3ebbc65f4fb2939bd3e2aea4f4f8ecd9dd3e1656574f8b9599d3e168e474f8f639ed3e2ce65b4f8eb99ad3e2c564b4f8ab99cd3e852e534fbcdb8795ac69f1dbf21a7db53cfa9f0b8f2ea7d5e8c9f1d6d4f8f279e4da9a9f0a5f3aa7c793cc29d554f8a2a9953e3b6a454f8b159e53e2a56594f8b399a53e16e6494f85399c53e3e16514f858597a3ac29f4a4f20a7c755cfc9f1fd72f27c235cdc9f79f72727c55d4ec9f0b2b2b27c5caccc9f16732327c75ccf49f162b2d27c55ccd49f429723075293e3cba724f8f499493e7d22624f854d9093e2b367c4f8fcd9713e2d366c4f8ecd9313e10b6744f8afd9513e134e644f84339113e3f8e784fa7c79613ec09e684f8ac19213e3b06704f8bc19413ef31e1f2eb027cb284809f4c8f3fc7c2a4cbf1f169337c7d9e3c3c5d4f8f8f499de3e3c4a578f849287252cf1f6a67374751e3e3d267b8f8f3696e3e12da6b8f8b4b92e3e2e9e738f85af94e3e39fe638f8b7f90e3e3bae7d8f8a2e9763e158e6d8f8f639363e2d36758f8ecd9563e1536658f9f4893e8a8b1f7fc10f985e63e38f6598fa2539a63e154a498f8e28821e2e31f1d9b0e3d5463e3a92618f85a49063efbea5a66bf47c5b64a04d5e8fb44782122dd1f163b2747c2feced1f0b472b47c531ccd1f1ec72347d4a3cf51f4a8f2d47c78a4d51f1e65258452a3e1792728f85529781aa51f1e933147dec9c851f145d3e47c794cb91f09653647dbe9c38394c8f8acd9d23e5bf651b6aa47c2004c91f17492247c202474f1788f8f439623e291a58c6b447c2004911f17493847d7c3c2891508f850c9823e2c32408f8f2b9fc3ea72e55f6af87c71c4de1f2327184253c3e1002770fb4eb95c3e9a1e670f907d91c3e12367b0f8e8d96c3e2ce66b0f8eb992c3e2c56730f8f3594c3e3b6a630f8ada90c3e38aa7d0f852a9743e2bba6d0f8e1a87a029a1f08013a87db95caa1f1db53287c56d48a1f14553c87c7154b21f0a553487c7a04921f1c353887c5774a21f68493087c29ac821f16733f07c5bacbc1f0beb3707c506c9c1f16233b07c288cac1f1c4330c25983e2b363e90a307dffdc3cad7a0f84009683e180a6a0fb4eb9283e7022720fa6079483edcae620fa75b9083e3b6a7c0f8ada9703e14aa6c0f8e9087a02981f1fe53a07c83eca81f091b3207c5c6c881f16733c07c7dccb01f0bf33407c58ac901f0a8b3807c54c4a01f15b53007c2644801f1e911a285ffdec4ce5ff78ecd9bfde2c764ff785fd9dfde168e57f78f6399fde10ce47f7bcdb9efdebbc65bf7a8db9afde2f424bf784eb9cfde28aa1db4a9fbc766cc7ef0b4721fbc7b1cf36d7df78ba4977de28866df79de0937de6d2275f78a5485642abef1db532fbd0a5c8bef1c55271b5e7de2e9259f78fff9a7dec2ee49f78f2b9c7def1ee51f78eda987de2b6a41f7a14b9fbde38aa5ef785399bbde3ce64ef78ab99dbde2ee656f799b399bde2ce646f784b99ebde3ae65af78fb99abde2dd64af78e359cbde393652f78e8d98bde2ad642f78aee9f3de106a5cf78ebe9b3de2efa4cf78fe19d3de388654f78b29993de2e6644f78f3482472f1ef08012c7bc5d24d1ef162b247bc78ace1ef152b287bc59ccc1ef0973207bc2dccfeef0a732fbbc7c2cdeef08ab27bbc21aceeef0b0b2bbbc2124ceef144923bbc21c4f6ef55772dbbc7a04d6ef1ff125bbc77c4e6ef175729bbc7724c6ef1c6521bbc71c4faef0b572ebbc275cdaef086326bbc5a64eaef08a51c31555de100265778fff915de14aa79779193965de118269778a38925de39ea71778a7a945de388616ecb0bbc200482ef1e5d3f3bc2624bcef0a6d373bd899c9cef1d9b3b3bc58ecacef0bfb333bc2d1c8cef1ec73d3bc219cb4ef79b7353bc2a6c94ef1f9b393bd46dca4ef169b313bc216c84ef09d73e3bc5aecb8ef09a7363bc7f1c98ef14553a3bcb284a8ef1db5323bc2a4c88ef16933c3bc58acb0ef1e2b343bc558c90ef5931383bc728ca0ef6a67303bc59cc80ef09733fdbc5d5cbf6f15d737dbc29cc9f6f08cb3bdbc29acaf6f08ab33dbc75ac8f6f6db73ddbc7a04b76f63b735dbc5774976f1e7d39dbc2cf4a76f1fa305ab58ede100243b78a219f6de6d225db78a6087af2db6f1e0926dbc2914eb6f14592adbc7d64cb6f0b3922dbdc29c2bb979b7bd60966dee7ae69b7ad65926de3a9271b7befa9f31aa36f0a9b30dbc7e6c836f169b3f5bc216cbd6f09a7375bc7f1cfcad4eb7b95b9dade7d9656b78f8599ade291646b78b399eade3ae65ab78b159aade2dd64ab78f359750ae56f48e7049854ade106262b78b8690ade17667cb7adeb972de56a26cb78fdb932de10ee74b7b41b952deccc264b7b79b912de13ca78b7b4eb962defe6e68b7ab6b922de298a70b79364942de11de60b785d7902de98ae1db4bf9bdef54be6f16c53beb5bcde10024f378ba49dcdea66e5737ac9b99cded26e47378a219ecde38aa5b3785399acde3b6a4b378b399ccde3a8257d6a99bdd4dcc66f5237219bde4dcfa6f1ff92e9bcf444da6f3311269bccaa4852d75378b07954de38226537b36b914de3ff27937b84b878bab26f4e37349bd44dc926f1c11389bd48dc2c1d5137a06a984de3ff2413785f29f8de3c5e5e37a14b9b8deb12e160ea71bc29ccec6f15732b1bc5dcccc6f1673231bc75ccf46f1f732d1bc5bacd46f141b251bc746ce46f156b37eb548de100262378ba4908de2f427c37b4ab970de3b6a6c3785f2930de39827437a14b950de14e664378b39910de3de678378485960de4e2a1590b41bc58ac906f092b381bc54aca06f6e57301bc59cc806f1d733febc2dccbfaf09e526cb5bf5e2bba4fd7ad4b8224aefaf1c110b0755f5e3de667d78f9591f5e2b227bd78a54823d2b7af2b5135ebd4f5c97af08772f6b5cf5e14da68a2a9ebc2314c7af1fb721ebd375cfbaf0be52eebc5f14dbaf4b970b075375edcae75d7b4eb9575e2f8a) (ReplayFast.packedGroup 6 0xbdb26afc24ecc55d755f8a1c9557e3c3e565eb2afc58ac8abf092b3cafc54acb2bf167334afc75cc92bf0b7338afc29aca2bf09eb30afc586c82bf15dd3f2fc9c1414455e5f8a618508adcbf2dfb17005397e3b16765f8ae592342acbf1fb73d2f5997e180a465f85b09471af4bf7a0f2d2fd5ebcd4bf17a1252fc247ce4bf1e05292fc7b5cc4bf1619212fc21dcf8bf0bb32e2fd317cd8bf17c53b375317e813e745f8bdf9517ef73e645f84489117e2922785f8f989617e29b6685f8ecd9217e3fb6705fb3379417e39ce605f84369017e16927f9f8e7882f9abf3f679f37cfc2cf49f3f09d93bcfc27e4af3f1cfd045c59e7e1332479fb16587ee2f73f1ebf3ecf56e7e2d366b9f8ecd92e7e2f36739f854d94e7e3fb6639f8e6d90e7ed4e20b48becfd967cecdd5d9f8f6c9b67e3da24d9faf939d67e1172559f8e7e877e2cb3f098922cfc21b4f33f1dbf20cf5667e3ff2699fb5f79267e3e5e719f8a789467ef31e619f93b882d22833f1e5d3f4fdc27cbd3f1c73374fc51cc9d3f2e013b4fd1dbcad3f6e2f334fc5e9c8d3f1fa73d4fc219cb53f1c67354fc71e4953f169b394fc266ca53f1d9b314fc216c853f0bdb3e4fc72ecb93f093b364fc2d24993f1d493a4fc7dc4a93f7627324fc78a4893f08413c4fc7f74b13f0a3d344fc5c24913f08393a535c27e14be509fb6e79827e3c9e516ea04fdd9bcfe3f09892f8fc297cd23d6f1f8fd993c7e5c02771f8bd395c7e3f4e671f843391c7e38ce7b1f8b4d96c7e13366b1f8ecd92c7e10b6731f8fad94c7e17b6631f8e2390c7e2d4e7d1fba539747e12766d1f8ea49347e2db2751f8f849547e3fc6651f8f149147e385a791f8e289647e3d3a0ab0b48fc704c923f6837388fc5c5cc23d511f84529b282c23f476f208fc7afcfc3f7c1f2f0fc79fcdc3f0a7f270fdf7bcec3f4aef2b0fc5454cc3f1473230fcb804f43f17a72d0fc5a6cd43f16bb250fc21ece43f1e27290fd41bcc43f1e99210fc214428f17c1f84009707e3cba6c1f8f499307e3d86741f8a2a9507e3d6a641f8f109107ea4de781f8aa09607e2f7e681fbef79207e2b06701f8ec19407e2f06601f85ee9007e287a7fefb5f797fbe8d6a6fef8a8a93fbe14de77ef8b4c95fbe2f7267ef8a3d91fbe13367bef8f5d96fbe384e2818b5f7c7fe497df1f2f39f7de63ca7df1d9b31f7c566c87df7c6f3a535f7be95de5def97009b7be2f4e4def84339d7be38ce55ef8b4d997be3b3645ef842d9e7be3eb659ef856d9a7be17b649ef8acd9c7be127651ef84a0987beadde41ef85ce9fbbe16925eef8ea49bbbed2ba4eef85509dbbed41a09f0ab77c2ac4cddf1cb12377c5b44f5df0aa12d77c78a4d5df16a90f2452bbe8d6a72efbe7394bbe3ff262ef84f290bbe175a7cefa9cb973be157e6cef8400933be28aa74ef8f5a953be3c4264efa937913be2e8278efab37963beaede68ef841a923be2bba70ef8535943be3cd660ef8b39903be3ae67f6f8a0d97dbe2e566f6f9c4793dbe2aea776fa95b8806aaedf152f33b7d37043f5d476f8f2e9edbe3a325b6f858c9adbe2e324b6f8ba79cdbe2d9e536f8ee798dbe107a436f8b1e9f5bee94e5d6f8ecd9b5be2c764d6f84bd9d5be10ce556f9700995be8d6a456f8ffc9e5bee54e596f8e479a5be3c52496f8f329c5be13a216f8a8b7c71ccc2df0a6d20b7d899cfcdf57a32f37d949cdcdf5de32737d1e3ca7ed766fb3378583aacdf14433937599be4d92466fb4eb9e9be13ca5c6ead37d1a9c3cb96a6f857e8751294df144331dd5c9be3d46237ca937c2004c4df1f612137cc79c3d017c6f8f6c82502b8df26c93637c558498df0a733a37c55cca8df4e373237c59cc88df1d733c37c7154b0df1ef33437c7cac90df172b3837c55d4fbed506f8f61981bec5961d42a037c7b0cff5f16f92fd7c57e4df5f09d9056153ebe3d3277af842882ee2af5f4f0f33d7c5fe48f5f1ff93dd7c2f94b75f17e535d7c7d94975f09e539d7d423ca75f602f31d7c5854875f17153ed7c7eccbb5f1c7336d7c51cc9b5f091f3ad7c7a4cab5f7f0f32d7d0abc8b5f16573cd7c7f5cb35f143734d7c775c935f176738d7c735ca35f155730d7c795c835f14d33f57d4e5cbd5f17a73757c219c9d5f1c673b57c76d4ad5f169b3357c766c8d5f085b3d57c5154b55f0bdb3557c566c955f093b3957c275ca55f7ac13157c21b4aacd42af8f499f2be915e5caf85d89b2be2f624caf8e149d2be11ee54af8b7b992be146e44af8a699e2be382258af8bd39a2bec0ea1e48a457d02bce15f53972857c76d4c15f1455055f502be3d7e7f2f8b0797cbe10da6f2f8e0893cbe965e772f844895cbe2922672f8bcb91cbe38ae7b2f8f9896cbe5c026b2f9f3987d6a965f1e5d3997c7a4ca65f17bf3197db8bc865f1e3d3e97c24f4ba5f15833697c760c9a5f17833a97c2f74aa5f143d3297c7cbc8a5f31df3c97de63cb25f1d853497c766c925f159b3897c776ca25f1fdb3097d0dc4825f74a73f17c7524bc5f3721261e5b8be3cba4e2f97009d8be2f4e562f8433998be38ce462f8b4d9e8be3b365a2f842d9a8be3eb64a2f85ed9c8be2d76522f85c3988be114e422f849d9f0be16925c2f98439b0be3ee24c2fbb139d0be39e2542f8f14990be3b2a442f8fca9e0be3fba582f8e179a0be13a2482f8f319c0be3962502f8ece87932c05f5fcf2017c5f14ff9f7f0f0b0757f3ea59e6fcfa6e793f3efe1e47cebbe7c26ecaf9f0a2733e7c720c167147cf8b079ef3e10da5bcf848f9af3e3dae4bcf8e089cf3e3d7e53cf843b98f3e2e2e43cf8edf9f73e14be5dcf8bdf9b73e3c9e7ce6a6e7dfc3ceb9f4acf2ae7dcb3ccb9f080122e7c71dcf39f087f2ce7c225cd39f1e7f24e7c253ce39f1e5f28e7c747cc39f0a7f20e7c275cfd9f53972f67c7044dd9f1db52767c56d4ed9f7ce72b67c7154cd9f0a552367c2eb4f59f4e372d67c7a04d59f14350fdf52b3e3c1e72cfa9cb9cfdaa59f6ccf3167c29b4859f1fad3e67c2afcb99f554f0b075b33e10ee4ccfa3c79d33e2e2e)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b6f80c2a6d3e031dc77780c2c1cc27daf01fb80b3c062dfe8f01da808543bee031e5d5b80f6c05ae03170f4b80c223dce030a0f5380d6bfd8e0368ff4380c766df6030b035d80c220c7615db018bdfad403360317ed0b2e7ac062e92ab018ee4b2c06984e8b018b48bcc06f78ab301845e87d53a6030a5d4980c23a45a6de3018f85a8c061116c3018a45a0c062ce6fd0184b9af4063ae6dd018bb5a74062dd6ed018a0dab40639d6cd018f35a34061446f501f8808588b6a031dbf6a80fe4052a030b3f7280c58bd4a0317c56280c58150a0378bf22b37e4063d26b9018be2b6406e6fe99018f36ba40612daa9018e97b240610ba89018b0294ffbe2037d675880c290da20315dd4880c2b4dc203157d0589684063b365afee080c71e50203d6017f00c2a0d7c030b976f00c7ddd3c030acf7700c5a7d5c031cdf6700c53fd1c030bff7b00c7cfd6c031d0d2b7f75806bafe9601a9bfb98067d96a601f600b18062f428601acc1be8062e2eba018f2eb68063d269a01fe00ba8071402aa018a9eb28063aa6e400c500c7975e40382015900c7655a4030b954900c207dc4030b5f5100c2b7d84034f7f0a2f608063b7ee400fe00c5905780308f76e00c5edd38031d0d72007b0062e92ac018498b300663428c018fa8bd0063b92b401abdfb50067d429401a0988e88bc80317a15200d3ffd88030a414200c2ec5f00317b15c00c50a5b00316f74c00c28ddd00309495400c5f1590031e054400c2f6de00317db5800c20eda003169b4800c266dc003179b5000c2eed80031dc74000c51ecffff15bb2fffc2ae4dfff511f0b9b53ffe2f7e77ff8f4995ffec7fe67ff8f3691ffe12da7bff8ba796ffe2a1e6bff842e92ffe2f8a73ff8f0294ffef3be1ec6b1ffd57fc87ff0b8f3effc293cbbff09f736ffd6bfc9bff17c53affc7814fa6155ffbb7f997fe141e45ff8b0f9e7fe2f8a59ffbc5f9a7fe3c0a49ffacef9c7fe3b3651ff85fd987fe298e41ff8f639fbfe7d625effbf6f9bbfe14ba4eff8e8e92a3aedff091f2b7fd54fccdff5aff237fc766cf5ff1d07363f56bfe10ce5b7eb57fc797495ff0907397fc2c1ca5ff1707317fc5a6c85ff179b3e7fc216cb9ff0a9b367fc771c99ff083b3a7fc76eca9ff0941327fc752489ff09a13c7fdbbf4117158ff9ff587e6ad1ff473f247fd54fce1ff2e01287fc5e9cc1ff0867207fc5a6cfeff1d9b2fbfc241cdeff17c72f1f53dfe38ea777f848395dfe3a0e677f8b4d91dfe3b367b7f8bd396dfe5c02783eb5bfc70ec96ff70bf0b1d5cdfeaa7e667ea9bfc2fccc6ff2a0921bfc59ccfaff0a6b2098575fe29166d7fa53f8f4429aff1e933abfc2e3caaff174f32bfc773cd0d9457f8f499e5fe3cda597f84b69a5fe2e9e497f8e7f9c5fe2dfe517f859f985fe28ba417f8e869f9fe158e5e7f8f639b9fe2d364e7f8ecd9d9fe1536567f8ee39a9faccff78bf233fde0fcf4ff7e472d3fc766cd4ff1d07309f529fe64924130b93fc59c41551527f8400989fe3d02427f98f382382f8ff09f92e3fc285417f16c7f8be3984fa98ff167b3a3fc79eca8ff169b323fc266c88ff0ac73c3fc28ecb0ff1fa73f335a1fec4ce487fabd19c1feca4e507fb9eb981febbc6407f8ecd9fefe3a925fbf85a49befe168e4fbf8a639defe3d8e580cabdfc2004cf7f174923dfc79acf77f156b2ddfc75ccd77f1f7325dfc522ce77f177329dfc7724c77f3ea10f4050efe3ffe7dbfb0df976fe3c326dbf8ac7936fe3e9e75bf8e67956fe139e65bf8e27916fe3dee79bf8f01966fe109e69bf8e86926fe38da71bf8f08946fe2f8a52beb0dfd8afc837f41313f5fc7ffcbd7f1f8f375fc7fbc9d7f175f3b5fc537cad7f1edf335fc217c8d7f080f3d5fc780cb57f17c5355fc5e7c957f1d0d395fc7844a57f78bf239f58afe3ffe42bfa0989f2fee97e175eae5fc566cd97f0947265fdeb042cd974bf8407952fe3c0671deb25fc7814167144bf8b8a9e2fe112a58bf97009a2fe2f4e48bf84339c2fe2d3650bf8ecd982fe120e49dea05fc741cc28d7f3f84f697cfe39aa6f3f8b2e93cfe12ea773f914d87b1aae7f1d1d339fc2c74cccd473f8e869ecfefc8e5b3fbc1f9acfeaa7e4b3f8ecd9ccfe3a0e5e3ea99fc27b4c67f4ba73f2b50cfe13da7d3f8e6a87932ba7f1e93369fc21cc9a7f17b30a695d4fea3be553f8acd994fe6e06453f8ecd9e4fe2c76593f84339a4fea58e29d0a49fc7354e27f2077313a544fe178a6926b09fc7974827f51df3f1fdbbf4bc7f1e5d371fc25d49c7f1e753b1fc2b54ac7f16d5331fdb31c1679463f84ba9e8fe3cea5a3f8f6a9c34ad47f1f0b251fdb684e47f16733b60548fe15a2623f853c908fe12f27c3f8f3c96102b87f16c5361fc2ab46c694c3fb8a39d0fe3a1a543f8acd990fe3b36783ea21fc58ecfbcd783f8b1d960fe3d8e683f8433920febcce29d0b81fd0f7ca07f179f301fd8f7c807f62673fefdcf5cbfbf57a337efd949c9fbf1d9b3befc7524afbf0b4933efc536c8fbf0b473defc7b1cb7bf7df535efd924c97bf0b0939efc2a84a7bf6a0d0f1458f7e3c065ddea1efc7c34fbbf4aa7261d5777e8ace7ce6b6efc5b149bbf1e033e835d77e3d2655df8f639977e10ce7380a2efce704f3bf1d9b2cefc741c93bd69dfa0c08588a93bf5ce73c105c77e38da179ea8efc5784c3bf141104a05077e154a1e28bf6fdaa9c7d615edf850c9bb7e77ce5f46a76fc2b1cedbf1ec72b6fc5a6ccdbf1d9b236fc70ecf5bf1fdb315756b7e10026adf8ba492b7e126272df8a9894b7e3d2262df84c88fe5a85bf1f0d0f6b5f37e3ffe5cdf84c79b37e17de4cdfbaaf8227ae9bf1c5f2a6fc593cfabd64df853482b4289bf1c3b3c6fc58ecb1bf093b346fc5a6c91bf1d9b386fc216ca1bf09a7306fc5f1c81bf1c673f2b5fd7e2e925f5f8e0d9bd7e5b1a4f5f84b99dd7e2e522f98abafc7974cebf169923afca224f6bf14b92dafc74e4d6bf0b3d25afc5b64e6bf15bd359354d7e3cba635fb10f90d7ebb3e0940beafdd57c4fb95d5f94d285baadabf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15574690d477c15adf521f9c0ad486281ed52184fba5486a3be1c0ef290e14842ceda5218b8bb148610eeb920c290c595df2439d81051b6e4879c42d9219347a6487b702e921d5c0aa486fe96c9218e96a2486cb0ef1218ea7ac4862abed12185bfa448612fee1218fbfa84862e3ec121850ca04863c0abdc0ff10c54157b81be218b8ab78865c029e219c0dbb8863a92ae21a83885e9b9c430a5f4710c793dec43f2215b10c7c55ac431fb74b10c2415cc43ca215310fe8858c431d2d4310c58142a5dfa21d5c0ae886d47eda21eee0a688651ceea219f65aa88737029a80e510dfd2d14430a0564607c887af82b2218b74b48862c3292218a4ab8886162aa221850cb08869b0e8221d5c0bf086d47ebc218a0db708614369c218b0dbb0863c36ac218b39b30863ae68c2185b9bd0863ee6b4218539b508614d6942184f5b90862a56a4218b85b1086144684218b11be086bc62b821c7e0b6087204298218ecdba087e042a821dfe0b208765828821ea60ba303e0431f7f5810c50dda0439d810447640863d26e0218b1da80863d8ec0219ad0a00863cdaffc184b687e737f83efc16fe0fce053f83afc10aeb7bf062e1e59ded7e0e76059f831fd72cef63f062e3ef7c1846badf073b021ff6ebe0c247d2f8317bf73e0ebd054f83f3c163e0c79dd0f831dd77de0c25fd77831d2d6de0da77d378329ef75e0da8fd57834a6f65e0c20fd17839d8157807cf07a182b3c1ff60b4f07538293c1e1e0b8f06176ea3c1eee0980eb8783d5c141e0c72b5fb8365875ee0c5f150a01ddc18a0da77061436edc18b39ab7063ae6cdc18535a37061236f5c184f5ad706d4ae0a22eae0eae052b836a3f72e0c286d4b831d7362e0c27ad0b8316237ce0d29bd738316d76ce0c74fd33839d8174e0f7a04141da9c1bfa5b2707570289c1850dbc7063ae6b1c184f5b47062c4691c1a537b87062daea1c185dbb07063a7e81c191a78777bfd830b755f60d6bfdbd83553f4f60f8c05dd831d9b5760c7f6d9d8381814760dfd2ded83ab815b60c506dad830a1b4b60c586dcd8316735360c75cd8d830b734360c29cdf5830a6b5d60c27adb583152b4d60c288dd58316235560c2d0d9583c8c14560c7edde58392c15960c7f7da58379830aeb64b07a982e2c1f460a8b07e482c2c18b0aa0b062a2afcc18b8aaf30628e6dcc18fd9a73065c02ecc18fd3ab30638ceccc184cda330610b6f4c18f3dad3061276a4c0ea60e760529830ad77260c9b24730da4c185a4b13063a9284c1adeebe3069a82b8c1bf06b6306128298c18aa08c6bbd1831c0f5460ca7bc3cadc8c18517a23062a6ef0c18eabac30653de152ee860c5ddd21831fd77060c2dfd41831d2d6060da77d01836a3f7fa0ca7bd7e839d816fa0c28fd3e83170f77a0d29bdb601af41c7a0b3d063b7ebb40c7a0c7a4dee831e6d5ba0c25b5ae831d2f4ba0c2175ce830ac753a0c271d8e83169b43a0c5e6df6830a9b36306ed067382db418ecda6d062b36eb418e83aad071282cb41bfa5a2d075702f3418a0dacd061436d3418b0da4d062ce6e3418eb9a8d0616e6c3418539a0d0614d6fd4184f5af5062a56dd418b11a75071a82ed419700ab507ea82cd41a537a95031a8376310f177d5063c5eb541c7c0b5506a8629541ba50b9507360257b0d2a0c777d8a830bb742a0c58bdf2831d3f5ca0ce61db28376314ca0c9b25d2832e0154a0c283d928317c53e7362507fc82f141c8a0ac5065c02d141f120824fb228317a770a0da59d4283169b60a0c58bd02831f5b297a7f9073c82be419700b7906d2ce1e2ecf20f5905dc8316235720c510d9c831c434720d4ef5ec831cad5b20fe904cb0dd64184f5a5906e3b6e6418eb9a99061436c641edc0a1906121efa41aeefae906178ada41f520a6906e3b61faef520c588d548314436520c710d14834e270b5f7c9062f8a5dded920c7975a48309754920dd51c3ce9e24185baa89070482c2418a5bb5e030483c4417e20f7105788314256bc07710798829c41d620bb10782029a80d620c235daf01cc41ebc0a31062a0af4418f49ad1063c4ad4418492a51063feee4418be2a9106566249dee220d15fd0883b8417c20c247caa7db841ebc0b6106284a9841efc0ba1063a3ea8418e56b2107b7028841b51fbc1064d1eb0419954b4106105e9041b09fb81073702a0418b02b01063b8e8041846bbfe062d36bf818fad9d283bf0309ed4fc0c5975df030ac757c0c5a6d9f031dc7249f63e06e942f781aa70ade06e4e238f0ebc0c78152f031dbf5cc079e066622a7819504b1e067a22bb80c3c0c2945f703145117806ee067f12ec00edc0c72b557019b818e56bae07e702ab818a49b2e062d468b818f5194ef3e703141b59c0c286da703a58149c0c59cdc7031d7351c0c29c587031c7141c0c29cdfb031ff35ec0ce15dbb033f89049867606bceaed818449ab6062836cd818f0da36074b02f5818b39ad6063ee6d5818539a56062e16e581aa479a61b4b03141b62c0cb6350b0316737cc0c29cc7f11b9818f49b6607c30299818f36ba60612daa981d8c0b26068afe8981842ebc6062e2a53fed8c0c5255a3030b1548c0d4ffc3f39e181c0c0a8606162ac181b5bf8d6830303a7010f2e7fa061432be818be287523bd030b3f4f40c72fddd0308bf5740c58bd9d0316054740c5f15ed0378bf2eef6da06171ed6818ba7a5a062d9ee6818ee7a9a06149ec68184fba1a06391efa81ad7faea062f8ada818b029f4c335031e5d7540c7a4d5503af016540c7895150309257940c749565031e9f6940c2e7d2503161f7140c7fdd4503082f6140c5f15050316057e40d677d79031d9b6e40c71ed3903097b7640f020559031d496640c2d251903d8817a40c2a6d69031f9b6a40c5a6d2903085b7240c5aed490309076240c7f1d090348d37c40c2cf57103088329e376207c10298818b8fba207e102a8818e8fb220629e28881b57f911d3e10371db5840c288da1030b434840d35054101e0818a44a82067fae0940e040c2f6d0103083b7f80c5a6d7e03) (ReplayFast.packedGroup 6 0xb297088c7ca542231cd36088c2b4d02231e297f08c534d7c2316f56f08c5c753c235021042f7b8462c1eae118f2eb38463d268e11e508bd847a022b611849eb5846150696118ac1b98461706a611853fb18467d228611fe30be8461536ba11845fb68462d369a1184f6ba846290eaa119c588203394231e934508c79b5e423096d5908c2a5da4231e774908c5d3dc42314ff5108c20a58423087f4108c21bdf8233e915e08ff185b8231dc54e08c2a6dd8231e9b5608c5a6d9823099b4608c2b1de82315db5a08c2beda823085d4a08c7175c8231ead5208c58558823097f4208c5a25f0238e616c086e046a91e0848ec08c224d3023388f7408fe985502315636408c2bbd10231ff97808c7d15602316d90e97740462b7e9011fe30b804732c2a011c008b0046162e9be0c008c2005ffc317495ff0c7ac5bfc309b14ff0c58dddfc31cf757f0c51dd9fc35ec747f0cfa45efc3090b5bf0c5c2dafc3553f4bf0c59cdcfc31f7353f0c7ab58fc31e1b43f0c29ddf7c314935df0c224db7c30b63235866f87fac2ebe18ffcaaf8617cacbe1c5b0a2f8715c2f3e18a49acf861126d3e18e51a4f872dc2e3e1ff70a8f867d22c3e1854da0f862b36fde185cdaf786aa7edde18b4da77863b36ede18bcdab7863eb6cde18a9da3786100ef5e18a43ad786170ed5e18563a57862c76e5e18443a97863b0ec5e1c0f0a178613daf9e1dbb0ae7863d5ad9e185b1a67863ec6e9e18f46aa786cec2c9e18b39a27861216f1e18b15ac7861092d1e18a24a4786159ae1e18438a8786136ac1e1842a82d3303c35de704977fb863cbabee18e8cb7b862e329ee18f8cbbb862d1eaee18ee2b3b86a9da8ee18452bdb862ca2b6e1847db5b86e31e0bb8cb70c7975cdc316155370c54558dc317154370cb805f5c328635d70c219db5c31d9b4d70c566dd5c33e915570c7c6595c354ed0b4762b862836f2e18f0dacb865b1ad2e18b39a4b863ee6e2e18438a8b8614e6c2e18f85a0b862e16fce18424af386a91edce1d270a73862c2aece18a8aab3862e2acce19700a338650c6f4e18433ad3863b36d4e18acda53867d22e4e19c7d85a3b49c380e16270c253d09c317af7c70c24bd71c33e916c70c771531c316997470c229551c30a9b6470c566d11c377a17870c5a6d61c31d9b6870c799521c3153b7070c58ed41c308676070dca0c3c5180e18f2ebfd876ec2bf619f48b7d863e329f618b47bbd863a9eaf618ee2b3d86f49a8f618f56bdd87420208fadbb0c2a6daec3159b4bb0d54fdcec3169b53b0c766d8ec31ead43b0c7d6df6c3153b5db0c201db6c314874db0c2b1dd6c3163b55b0c221d96c35de70a9762d863cbaf3618f49acd863a7ad3618b91a4d862946e3618f37a8d867d22c3618ee2a0d8647d654ecfeb0c5efd7ac39d616eb0c793c7d219d61aa9fbb5879ac2ad61fd30ae5839ac3141b46b0c786deac32d8d5ab0c59cdaac31f734ab0c29cdcac31f0b52b0c5c2d8ac332a942b0c2125f2c3548f5cb0c2afdb2c31ead0b5f665862a7ee96185dbaa586149ec9618e5fa25863a2ef1618ed7ac5867d22d1618ee2a45861536e1618acda85862d36c1618ecda05862bf6fe618433af9865c02de61ac63a79863d5aee618e9fab98764c2ce61fd30a39862836f6618f0dad9865b1ad6618b39a59863ee6e6618539a99863e16c6618b85a1986a91e3324fd30c524d74c308936d30c2d8d34c31f637530d318554c337996530ccaa514c33fb97930c71e459a5b2618ffcb498617ca92618b17b8986cd62a2619aabb0986392a82618e3287dbbf8c30b755e30c5835b8c30b173aaf671862a5aec618556ab1868362cc618b87a3186111ef4618a87ad18613ee4466ea30c5844383d94618b088513bc8c3f0610f2e69186176ec4618b06856db08c317497c30c72e570c30a436c30d0f4530c37ca17430ca62d50c3095d6430c8c6510c315692ae87c18616322e4ad830e0605a0c3fe2111fd641877c4243def030eae0540c3141b6030c586d00c3ddc17fd0c59cd7f430b736fd0c29cd3f43152b77d0c7edd5f4327dd67d0cad451f4359837bd0c2f7d6f4355fb0f6b75e86100297a18ba4b9e874a42a7a18bd0b1e875e4287a1d6d0bee861362bba18ed8b6e863a029ba1b2a5bae86c076aba1853bb2e8628368ba18b0dbce86e3b6b3a1af3ab4e862ce693a185b9b8e861446a3a18a15b0e862b5683a18535bf6861236bda18a95b76862b9a9da19693bb6863afa1634d6d0fca859b43eaa146d0eae05eb436a3f5ad0c506dab430a1b4ad0c586dcb431e1b52d0f77058b43167342d0c75cdf3430b735cd0c7dcdb3430a6b4cd0c27add343152b54d0c5c2d93430a2344d0c588de3436c6958d0f5a85a343cea148d0c2845c3431db750d0c545d83431f9f40d0c513dfd431ddf5f50c707dbd43083f4f50c28fddd431e3f5750d54fceccdcea18b08a3a863fbef6a18e07ada8665525046eb50e82852d4316577350c50dd4d431cd76350c555d0d4308d77d50c775d75431fd76d50c2b5d3543753f0b6b7aa86fe96aaa18e96b2a86cb0e8aa185088575be54392a15950dfd2da5431e1132c364a862e92e2a1d5c0a8a879702c2a1b51fa0a862836fca18e0daf2861436dca18b0da72864d1eeca1eee0ab2867d96cca18b39a328612e6f4a18eb9ad28616e6d4a18539a52862be6e4a18415a92861356c4a18435a12863fe6f8a185e5ae28613d6d8a18a95a62861262e8a18a98aa2862c46c8a1aafda2287d602f0a18fa4ac28612d2d0a19c2ba4286102ae0a18ae98d09b41431c976050c5d9d01431d2d7f90ca7bd7e436a3f6f90c545d3e439d817790c784439cdaf218b74b3c862c328f218a4abdc861432b721a6c3b5c8757029721b51fb9c862836a721850db1c862c3687218f0dbec862ce6bb218eb9b6c8616e69b218fb9bac8614d6ab2184f5b2c862a568b218b85bcc861446b3218b11b4c86bc629321b634b8c871f82a321f290b0c877a4283218bb3bf487e7021ce6de90e4085ba431d9b4e90c566dda43f5215690c735d9a43))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1492f918e08c564631fb76918c717d24630bb37118ed14544630bb376b0708c638f2300ac118c2dd5fda1fc318f0d8da2378631f3d0411770c62e929c318ee1bb0c62ba6ac318e5cb30c62ef28c318b29bd0c69882b4318ab4b50c62e6694318fbe87363c863fc61049f690c62c1a755ee218c5b6508631c650ea27e0c63f8a730cdc18c55643871d831844aa60c65c02e831b597852c350631da10f3a720c6601614aec418c5f55e0631fbd04066c0c7c0624830e818c2944786190319805828bbc0631c875018c8f842cb9c0318538a00c65b1affd1d4e8be7437fa309ed6fe8c5eb53fa31cd577e8c25355fa326d514e873f463d268fd18b08bdf4717a2b7d1a018b5f4629a697d18ecdb9f4617daa7d18acdb1f46e94287d18fadbef4611b6bbd18b4db6f4613369bd18f83baf46390eabd18b28b2f462a8624f6c5e8c2595e7a31e5d59e8c5845a7a3403149e8c766dc7a3159b51e8c5f1d87a3094141e8dd285fba31ed15ee8c7b65bba31f5b4ee8c236ddba3169b56e8c266d9ba3167b46e8c51edeba31df95ae8c730daba36fdb4ae8c5945cba30b3d52e8c78558ba3094342e8c266428f1f9d18a49ae7463d46d9d18b51a67462bbae9d1b7e88d23353a30a6b64e8c79ad13a3167378e8c75cd63a3090b68e8c522c711991d18e83b7e03c3a31c8f50e8c2ecc6015c1d19fdc8577303a3093f7f68c5834e9bdbed1aa9fb7b467d229ed18b2ebbb4647aaaed18563b3b46138e8ed18b4dbdb462f36b6d18e1db5b4639b696d18e58b9b461562a6d18b688e0638da31fc5217361b4768a20abefd68c219d75a31d9b330776b463cba9ad18f49bab462e46aad18a51b2b46295e8ad1a018bcb463cdeb2d18ecdb4b463b8a92d1847d953b3c5a317a75168c5a6c6831c2d18fa48809b05a30a737e68c55cd79a316736e68c75cd39a3090b7668c522d6d41acd18400b33462e928cd18411bd346c88eb4d18b75b534613d694d18b39b93463ae6a4d18539b13463e1684d18e85be3462892b8d1dbc882123b1a31e934c68c704dd1a39c615468e924591a3098d4468f5d45e1a31e6d5868c75b5a1a30b4f4868c5d3dc1a31d5f5068c53fd81a30aff4068cfa45fea3fc615fa8c2a6dbea30b3f4fa8c5a6ddea3080757a8c521d9ea3165147a8c2035eea317f55ba8c250c2fa9d7518f2ea5d463d26e751c1a8a9d46127ac7518541a1d462b06fb518ec1aed462f06db518ecba6d462eeeeb518e67aad4629becb518bffa2d462e1ef3519f48acd47f8c2d3518b62a4d4768a2e3518acda8d463ff2c3518ecd9413b06a3c4917ea8c717d7aa3164f6ea8c20053aa3e95176a8c7e5d5aa314f766a8dbd4d1aa31f0f7aa8c506d6aa31e1b6aa8cb6352aa3167372a8c7dcd4aa30a7162a8c71c50aa30a737ca8c7c2d72a3170b6ca8ca68532a3c0510f407a5462c1ea951de28b254742a289518f41bc5462b2eb15185bbb45463e7e91518b06b8546b34e554ed0a8c7a4d82a3fc6140a8c2eddfca30a4f5f28c72fdbca31d174f28ed145dca33e915728c7fe59ca30a9b4728c566deca30b9b5b28c58bdaca3169b4b28c766dcca3179b5328c76bd8ca366b14328c21edf4a3177b5d28c57edb4a3163b4d28c219dd4a30b7b5528c771594a316994528cb805e4a31c955928c7995a4a31c654928c2595c4a31e295128c5c1584a314d34128c7145f8a37da30b426f14616eadc51ca28a71467d22ec518acdab1463b36cc518433a314716c2f4519700bce4368a308016a28fe1442e9194518f2eb91463a32a4518b8cb11462dce84518b1ba5e43f0a380515c28c524db0a3141b4c28c786dd0a32d8d5428c59cd90a31f734428c29c5e0a31c715828c29cda0a31f0b4828c5c2dc0a31e815028c772580a332a919fd601461002ff918ba4afe462d46df918f51a7e46dfa2ef919bccabe465f4acf919a46a3e465952f7919252ade4614e2d7918e388c2132f23165173c8c5a3d4f23fee163c8c77150f2308a57dc8c728d77230bb96dc8c524d37231c7b75c8cb63557231d9b65c8c21c5172308fb1c7d7ce463d26b391854db4e462b369391aa9fb8e462d36a3918ecdb0e46100e83918a43bf6462c8ebd918563b764614ce9d918b1dbb646110ead918433b36462cda8d91ce48bd64616dab5918bf6b564617da95918f14b964629a6a5918fd4b16462c6685918adfbe6474d22b99185f2b664615ca9991ff48ba6462926a9919331b2646283689918f0dbc6462f86b1918b39b46463ee69191858bb864614e6a1918f85b06462e168191af1897a3bfd2317495f48c5a8dbd231ea34f48c594ddd23091b5748c5c6d9d2316734748c7dcded23090b5b48cf88dad230a8b4b48d78c5cd230b170ee469a474522c6918a49a1a461126fa918b51aea463d46da918b29a6a46dfa2ea91858baaa463f6eca91848da2a466f32f2918b39aca462efad2919a46a4a462c56e2918ec6826d3452317496148c506d052316737e48c2c5d79231fb76e48c7c2cc08d9c918f49bb24638baac91858eb32463a3a8c918ebabd2463c52b4918a69b52467d3694918f52b9246609217d4d248e1245892316c50b07612474e22f8918f6eae24613bad8918f11a62463f2ee8918a7baa2462b9ec891857fa22462ffef0918b3fac246dea6d0918f87a42467d22e0918a0da82463c36c09196c6a02462b36ff118b39afc463ee6df118ecda7c4614e6ef118f85abc462e16cf118433a3c466552f7118424adc465c02d711aa47a5c46b18ee7118f5685dfb4e2308016388c5d250e231e937d88c593d7623ee116d88c5a5536231e957588c265556231c176588c2add16231f8f7988c757d662314df6988c7b7d262309017188c2d754623165f6188c203d062309b57e88cfa457a23162b6e88c78ad3a23152b7688c2a6d5a23159b6688c59cd1a2309737a88c2dcd6a23169b6a88c766d2a231f0b7288c282d4a2308ab6288c5fad0a230b0b7c88c586d72230ac76c88c58ed322308677488ccaa5522314496488c524d12232e017888c75c5622309a36888c24a52223) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb758047a026158ea80984e3b20262d3688098bcdbc02639b6c130d804e1b442c1dd00985f0a402615c2d8d0f004c26254013091f6ff8700269f1e80098afdbffc617f6bff1adcf85febbfe31dbf4ff8c5415dfe3c3f157f8c297d9fe3d3f147f8c7045efe31e5d5bf8c7b0dafe322c14bf8c766dcfe3159b53f8c7f6d8fe309bb43f8c289df7e393f15df8c5f75b7e31c3d4df8c720dd7e317c555f8ffa0597e308b945f8c52e5e7e30b4959f8c2684ab4dd3f18ee7b918327e39ed171f8c5f1547e317ed2ddd70fc7bbe283f1858ba0743fbe316e75ef8e08c4149dddf18f27a77c62f7eedf18b07ab7c614becdf18400a37c63cbaf5f18536ad7c610dad5f185d6a57c6157ee5f18e08a97c62f8ac5f1cab8a17c62d7ef9f18fdbae7c6162ed9f1cf58a67c62836e9f18b0daa7c62ce6c9f185b9a27c614d6f1f18a95ac7c70de2d1f18aa0a47c628a2e1f18f40a87c61562c1f18a1aa07c63eb6fef1846dafbc629b6def184daa7bc62d36eef184cdabbc63b36cef18b2aa3bc63e0ef6f18ee3adbc6390ed6f184dda5bc62bbae6f18ebaa9bc63cfac6f1908482cf30de392f17d78eb3c575e3149d6d78c2fb535e364417578c7d6d55e374716578c5a6d15e314157978c70ed65e36bb16978cebdc3c5192f18528b8bc61562a2f18fadb0bc611b682f18b4dbf3c61336bcf18f83b73c6280e9cf18e43bb3c63aea88f0d678e33c599e3a2d135d8633c63962f4f1e198ad3c63eb6d4f1846da53c629b6e4f18b4da93c61336c4f18ecda13c61536f8f18e1dae3c62db6d8f18feda63c61282e8f18f14aa3c613e2c8f185848792311e31e5d7878c5fb561e30a516878e20c47d3590f18a0db83c62c36a0f18b39b03c616e680f18535bfdc63896bf71dc1885773bee317a14fb8c2c5ddee31c1357b8eb2c59ee30bb347b8eddc5eee31dbf5eb86ddc61002d7718ba4a5dc63d62e77184d8a9dc63b62c7718e64a1dc6386efb718436aedc6175adb718a3ba6dc614eeeb71e6b8aadc62836cb718e0da2dc62ce6f37184b9acdc62b56d3718a35a4dc614d6e37184d5a8dc6ce8ec371b7a3a0dc62bbafd718e5a8ba2b7ae31e4f6eb8c5efd3ae30a5f76b8c247d5ae308776ab8735c629268d718449bd5c6b70eb5718b5199debaae31ebf72b8655c74b62fe70f2b8c54154ae38db162b8c2dd50ae36d997cb8c2afd72e3160f6cb8c2eb532e316bf74b8d5f0552e371db64b8e91c512e3d47178b8c78bd62e38d4168b8d92c522e3403170b8c766d42e31fdb60b8f79c502e32cd77f38c5dcd7ce32fa51b93779c62e929e71cf58bb9c62f8aae718a0db39c638368e71850dbd9c6b61ab6718b39b59c612e696718eb9b99c6156aa6718b5ab19c63f1686718ad5be9c628d6ba718535b69c616d69a71848dba9c61356aa7185e5b29c62bba8a718fb1bc9c798e2b27184c9b49c639a692718b51b89c6b8e2a2718592b09c6bea282718ee6bf1c62be2bc71b5a8b71c63c929c718ee4bb1c610e2ac7184768513398e308014638c594de8e36fd15a38f46c54361d471996ba51c7dd62e47198caa7ac348e308016238c5cf508e3a5b17c38c7a8d70e316556c38cb35d30e314937438ebec550e3141b6438c706d10e316737838c25cd60e315f36838c7e2d20e3164b7038c552d40e3091b6038c526d00e3178b7fd8c7dad7f63b5b16fd8c210d3f63237d77d8c5d043931afb18f2eb3ec63d468fb18b2abdec62c1eb7b18f17b5ec71a8297b18a49b9ec68062a7b18be2b1ec6383687b18ecdbeec612e6bbb18acdb6ec613769bb18be3baec63ad6abb1ba50b2ec6167a8bb18fadbcec611b6b3b1f8d8b4ec613b293b18b4db8ec61336a3b1844cb0ec6117283b18e1dbf6c63e0ebdb184b3b76c6390e9db1a412bb6c63aeaadb18fc1b36c62ca261e6c6d8deac5eb63755f049f6d6c62ca6d5b18fd2a56c61186e5b1c2308208b4b630a7362d8c5dcd0b6316737cd8c7dcd736316eb6cd8c506d3363156b74d8c224d5363149364d8d398513631f3d155c7c6c62f8a2888d8d8e90c4141dd1b185d2a46c629fae1b18b108236343631e9360d8dbf45036316537f58d1a0d7d630a1d6f58c58cc80e19eb19c478806bdd6382b15758c506d9d630a1b4758c9a3ded6316735b58c75cdad631f8b4b58c592dcd63154b5358c29ad8d63091b4358c526df5630bcb5d58c27adb56315dd4d58ceb85d56308235558e2ac5956315a5100d62ac62e92f2b1972aacac64a9ad2b18ebca4ac65316e2b18a34a8ac616b2c2b1ee1882053056308937e58c524d796316a36e58cc06d396308e37658c5d8cde01acb18bfbb32c69cbe8cb18436bd2c6175ab4b18b39b52c6176694b18a8fb92c6163ea4b18535b12c6e5a25b86c258c2625f1631e1f4c586e2c612bad8b1903a8d6233163164f7458c56fd1e61a8b185d9b22c6c88e88b190c5bc2c62dd6b0b18f75b42c613d690b18b39b82c612e6a0b18eb9b02c614e680b18ff5bfcc62fd6bf318e85b7cc614369f319364bbcc61126af3194458524b9e635d5f0a1163cc6162ef73185dfb8cc36e6308016b98c5d252e630bb37398dbd4d4e633da56398c506d0e631e1b7d98cb635766316736d98c7dcd36630a737598c7c2d5663170b6598ccaa5166308497998d523d6663177f6998c7ab52663b7910b3f78cc63826a331f71882f7b86631cb14198c7d6dfa631cdb5e98c5a6dba63179b4e98c70edda63173b5698c7d1d9a6317a74698c5fedea6309c75a98c7175aa63a5314a98c78a5ca63516b1095694c639d2c53184748f86b0a631e937c98c2a6d72631c3b6c98c5ced326317a77498daec5526309416498c78a5126314d37898c2a247821b1318b23b44c6128e91318b4db84c63b36a1318a6db04c6396281318558bf8c628a2be3185289aec3bc63170b4f18cc55cb70dee31f918ab8c638c2ce318ab0a38c63f6ef6318e2fad8c61002d6318f40a58c614e6e6318ab9a98c62ee6c6318b39a18c63ae6fa318fb9ae8c62836da318e8da68c62ad6ea31907daa8c6716eca3197d2a28c783a2) (ReplayFast.packedGroup 6 0xb7543e4ff325f79308c55de4c21ddb793091f4ee466f263cbaebc9854daaf263d36cbc98fcda2f262d36f3c984cdacf2610b6d3c98b5da4f262ef6e3c9857da8f263f8ec3c9eee4a0f26167afdc98eecaf726d4de08b8eee4e9c243cb99dc98edfbb7262f7eadc9df64b3726112a8dc98e39bd7263f66b5c98a39b572614be95c98f49b97276392a5c98a69b172610ce85c98ecdbe7262b36b9c9f4e4b6726112299c98a48b60c3d393f1c954e4c704593933e9144e4c5b1413edf1c9c784bfc236393169768e4c5d3d239316c570e4c73154393150f60e4c7045039337cb7f64c2eb46035bec98f5fb7b2789229ec984c4bbb271592aec98a20b3b2638828ec98448bdb262922b6c98e48b5b262a0a96c98e08b9b262962a6c98fadb1b2611b686c98a6dbeb262d36bac984cdb6b263b369ac985f3bab263b8eaac98a3db2b261376511ec564c704de5931cc55964c297da5931c114964c793dc59362c75164c7044d1a1c2c9d0808d90305930aa110b87f326162ebcc98b8bb732610eec4c8ce64c5f15d9931c110f246b3263cbaccc9f264a3326167af4c984ecad3262df2d4c9be3fa5326382a579ef264c250d499309990fdc71327f11284c98bfcbe3263ff2b8c98bf2b632614be98c98f2eba327fe92a8c98e8cb2326163288c98ec7bc326171eb0c98ba7b4326107a90c98b1eb8326391ea0c9c064b03262f42eb08c064fb8248061ff498f2eafd263d26df498f5fa7d272692ef498ac1abd263b06cf4985c1a3d262f06f7498469add2617bad7498f97a5d267162e749bcc7a9d263b36c7498acda1d26380efb499f48aed261562db49846da6d261336eb498a3daad26390ecb498fdca2d26101af3498ffaacd263d32d34984f685f5326931e9371a4e31254693e14961a4fd52506931e257ea4c74957a933e916ea4c59453a930a9b76a4c5a6d5a93087b66a4c2ee51a9316990b577d5267d22b5498e08b552617c29549854db95262b36a5498b4db15263b3685498fadbe5262a76b9498403b6526290e99498563ba5262c76a9498443b252610ce8949c8a4bc5265c02b149aef3b45263f9ed008c8a4c567da011e149e0a4a8527b5a2ee48e0a4c7a4d02931e257f24c24957c931d256f24c554d3c93b38904177b9276262ae49f168b3927d0128e499700bd9278da2b6498f2eb59263d2696498b28b99261562a649ee04b19263eb68649846dbe92629b6ba498b4db692613369a498ecdba9263876aa498b9db292617768a498f83bc9263b8eb2498a2db49262db692498e9db892628f6a2498e43b0926137682498ebabf127f512bc49e8c4b712617da9c498bf6bb12613daac49a963b31261572d788c624c5e85e8931c135a24c5efda8931e5d4a24c7a4dc893e2895224e6e258893082f4224c5945f093b1315c24f8b45b093e8094c24f7025d0930ab15424c7d6d909308db4424c536de093169b5824c266da0931d9b4824c70edc0930bbb5024c7c1d80931dc74024c74edff13147b5fc4c721dbf1309bb4fc4c2ae5df131d7557c4fea259f130bed47c4c5fb5ef1309ed5bc4d4b1daf1314d34bc4c78a5cf13156553c4f6e258f134faf43c4c7a65f71324895dc4c78544d15db89b5d8b1a2337131e9375c4e762557131e2565c4c249517131d2579c4c554d6713165169c4c2ac527131f5b71c4c236d4713169b61c4c266d07130a9b7ec4c59ed7b130b276ec4c51ed89119d89b258bb6276262ad89bb18b362680628d898ecdbd6262b36b5898e2db56263db6958984ddb96262f8ea589ba50b16276a8285898fadbe62611b6b9898b4db6626133699898e1dba6262e76a9898f83b26263a7689898a3dbc626390eb1898ebab46263d2691898b28b8627f512a18985f6b06262fda818984f6bfa26a58ebe898a69b7a263c529e8984b2bba2613a2ae898574b3a278d128e899a84bda263d32b6898f0ab5a26149296898ee2b9a2628f2a6898b788a1db8d1385314344cebdc2cd9fa898f49aea262feada898e2ea6a26101aea898aa1aaa2629a6ca898b8ea2a263c52f2898552aca262f52d2898be0a4a26149a92f0f144c5855451315156144c7ecd051316517e44c2ac579131e936e44c7d6d391308db7644c5a6d5913099b6644c2a6d1913167b7a44c2c9d691317a76a44c51ed29132e017244c74954913082f6244d01bd09134faf3fe07e2263d7eb8898f0fb62271a12988984d9ba2262e2aa889844ab222638e688898fd9bc22628e6b089eb84b42262f429089848fb82271e12a089c044b022614beff08c044c76fd1611ff098bd3afc2638cedf099905a7c262d36ef09842dabc263eb6cf09849da5b431e1316cf26bf7dc262eeeb7098e7b8b803ae131fb7738465c263ee217a8f384c247d0e11a7098eccb1c26ec4214b8c384c297df6139b095d84c5b3db613eb0926bf66c275612eb098e08b402356131dbf6584e4c25161317bf17007cc263a92b309adeeb4c2613420838c984c5e9dc6131c675184dd8c58613320b4184e3505fa13169b5e84c216dba1339d74e84c7d6dda130bdb5684c24ed9a1356ef0b0763427d812f5098bd0ad427f812d509f484a5426296ee50985c7a9426103ec5098a82a14261766f909cab8ae4264d92d9098ffba64262f8ac008f484e442552130adf6484c577d1213d0317884ce3c5621315056884c86c4156191098edfb84263cbaa109f304b04263a328109858cbf8263b9ebe09841eb78262c7a9e09ad7fbb8263b36ae0984ddb3826144e8e098f61bd8262a0ab6099843b58262e7296098fe28720bcc1317bf5304d54fd8c135aff4304df91df4131d9b5d04c26edb41315054d04e7b45d413b5415504f7025941317ed4504c5145e41338f15904c2505a4131cb14904c5a85c413f8315104c2ecd84132b154104fdfc42c1dfc09c258b7dc378130aa505dc7702615629c099705a7b43d8131c135604c2ecd9813e0094604c247de813d4095a04c297d4811d409c258a50262e1ee4098a82b77c348131e4f6204c54150813d0097c04fa0257013165d6c04c27b53013)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89e985f4bc7a7fdd2b1e985d9b47a78462fae8c8f4f93a5c3d30be950f4ffba583d30bb340f4f1ba50dd1fee98400afba614d6dee98f35a7ba62ad6eee9d4e8abba62ce6cee98eb9a3ba63ee6f6e985f9adba61216d6e98a45a5ba62ee6e6e98424a9ba735d21e80e374c71e44f6586e98400beba72ae2bae98f40b6ba732d2cae8cd74c5d25d5d31df15574ea9a43b91cae98a24a2ba61092f2e98ef8acba63fe2d2e9c8b4a4ba7f9d2e2e98b39a8ba617e6c2e98e05a0ba754d21d70fe74c5d2579d31f0b6e74c7b2d39d31dc97674c5ca559d3aa696674c7fcd19d3080b7a74c75cd69d30b736a74c286d29d317cb31e0793a61002a4e985d9b13a7846284e9cab8be3a63aaeb8e98f40b63a6284298e9ccb4ba3a7fed2a8e99954b23a63e1688e98a45bc3a61516b0e98b39b43a63ae690e98fb9b83a62dd6a0e98a0db03a63cd680e98b8d9c583fed314495fb4c2125bed30b574fb4c21c5ded315f157b4c20259ed31df147b4c7fc5eed315d75bb4c5d5daed352614bb4c7195ced3094153b4c5d258ed34a2743b4c5665f6d316d95db4ff5a5b6d30a6b4db4c79add6d3167355b4c75cd96d3141b45b4c522de6d3149359b4c224da6d31dc949b4c728dc6d3156351b4c71c586d31f4541b4cb9cc13adfd698f2eaf5a722d2dd6984eba75a6b18eed698ecdab5a61376cd698b7da35a62f8ef569859cad5a63e8ad569de94a55a615fae5698ab1a95a615aec569a668a15a61126f969c118ae5a62e7ad96994468577332d3090b74b4c5c2d52d36ee164b4c59cd12d31f7378b4c786d62d3149368b4d2b84cec19169c0b4b85a62e16a169b770b05a63ee6fc30c0b4c5d25fcd314495f34c2125bcd31c714f34c77c5dcd31dc95734c7c2d9cd316734734c506decd3352d5b34c224dacd315dd4b34c55f45951e669e33487b5b4cd35aff11fd719a617d2d268c334c2005f4d317495d34c2c85b4d31e814d34c5305d4d364df05186a9a61002ca698ba4a29a61652f2698a38ac9a645260a30e934c781524d30a5f7134ff1a544d33d096134eaea504d3a06905ef7f1a75752bc69d034b71a6454e9c69c034bb1a62ce6ac698539b31a63e168c69848dbd1a641f6b469c834b51a748d29469ae54b91a69d8e5e8ed234c797588d315af4234c777df0d37e475c34d6bfdb0d32ca14c34c766dd0d315a75434c2a4d90d316934434c7e8de0d30b3d5834c2ff5a0d316994c54641a6b5bee069ac7388a1b40d351df6034d539cb3bd80698400bfea62e92bfa985f9b7ea612169fa98a98bbea61262afa98a24b3ea610928fa98594bdea61182b7a98490b5ea614d22c10cbd4c242dcf531d0b53d4c59cd8f531d7343d4c7c2df7531ff32d6f6eea63cbadba98ecaa6ea6172aeba98e3a87e7b57531f9b65d4caa5c55cd8ba98f2ebcea63a32b3a9858cb4ea62e3293a98f8cb8ea62c6ea3a98ec7b0ea6159e83a98ae7bf6a63b02bda98fc0b76a62c7a9da98aabbb6a613eeada98602b36a617d28da9c4e4bd6a70352b5a9dcd4b56a7f35295a9c2d4b96a64d2ea5a98b02b16a67a121c8ec2d4c5815c3a1f9a985d9a26a373530bb36cd4fc6a5335389a974d4ec6a55353e1d164d4e72a42d1d89a9cab88fe23e353c1a90b476c6a6610ed1a9934ba46a61376e1a98a5aa86a74202fdf0e0d4c5294c6e181a98bd0bfaa70952bea9f454b7aa7c3a29ea985d9bbaa62c0aaea98b47b3aa739528ea98a0abdaa6394ab6a98a52b5aa67d6296a98ecdb9aa61376a6a98b7db1aa6148e86a98f53beaa61672baa98bdab6aa795529aa98ea7baaa66aaeaaa9ac6487a3b95531e934554c826de5531e295954c2c75a5530a5d4954c2b1dc553169b5154c59ed855317a74154c5be5f95314d35e54c5da5b9536d310496672a7a952eca98bbdab2a650c6cca98b4da32a63ccaf4a98e32ad2a612ca65bcea54c5a15295338fb7254c728d495308716254e9604292584a98a27be2a61222b8a9fef8b62a74202165acc54ca25c1671e8a98a41aa2a6512e64bee454c20c51153f1297854c793d61531e5d6854e7ca521531d957054c2e55415377a76054c7e7d015315057f94c58445535bf298508b7ca6120a2a9acf94eb4a5de531d155794c2f7d9e531f0d4794c5845ee531e5d5b94dcbd5ae531d9b4b94c566dce5309bb5394c741d8e5317c74394ef4a5f65309755d94c79d5b653ab294d94c7f05d6530a7d331f6aca7a652cb298b9ca2ca63b420940f994ce23d665314e336c374ca63cba9329de94b8ca612eaa3298f3ab0ca62e7283298aeabf4a62ffa0b3cde94dbbf43cb9dd298af68d46b3a53a9290a0f7b4a752521c3ed694ea4a417bdcd2984f6afb431a53159b7a94c766d6a537edf6a94cfac52a5309653160794a62d06a5298f41b14a614a685298e3fbe4a6161eb92985d9ab343b25358c74c94c766dd253159b30136a4a63e1ac9298a82a24a62c2245def894c52d562530bbf6514744a62e1a5afec894c5c35c253553f5aa0684a61002c1298a0da04a62ce6fe298fc5af8a61196de298b37a78a63b8aee298b4cab8a6114ace29e314a38a65c02f629bbd0ad8a638cad6298af7a58a67dcee6298a22a98a6164214d8e314c5e9d0c5308677d14c5a6d74531d9b6d14c5aed3453159b7514c5f1d54533e912baf728a62b7ee228c514c5d95e4531cc55914c2b15a4531d794914ca62c39b1e229e7e489f7344536fd11654708a69ece8229ab6abf0a6828a56b4de14eae04ee09dc298f2ea70a63d86ec298e4aab0a62bf6cc2985fda30a62ff6f4298b4dad0a63b36d4298bcda50a61536e4298e7da90a63b8ec4298513a10a64f02f8299715ae0a6fd0ed8298ecca60a6e30ee8298444aa0a649e21c82e414c766d1053159b7814c26ed605317c77fe4740a62f361466c814c5065c0531fe90f14680a63da2c029857ca00a662120940ffe4c22e57f935a6f0a5c77f262b369fc99debbbf263b36afc985e49ad039f93161947e4f9f25ef930a0d5be4c5c35af930b177ad865f26a0de535ef3e4f1f25c861a7c98e328b5eb8f93) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf2d9c034acb662ce6d2d98539a4b679eb27560f16cfd56545b33f89616cc841c41f582d98e86a0603f9b308015e6cc5d25b9b31eb14e6cc26c5d9b30a57566cc70dd99b37ec7466cc2fa510b1f4d9c22cad366141ad4d9f7aca53663f6ee4d9c26ca93663c3ec4d985dfaa36309b316837c6cc7a0d71b317d76c6cc2c3d31b30c05746cf3cc47f11a8d98f6bb2366180a88d9c06c8583be1b31749586cc2055a1b31da5486cc2e95c1b31dc9506cc594d81b314ed27cd603667f12ff5985b0afd66d3aedf59acc182f7b3eb3627b04007bd66d6069358d7acc85042bf5cf598400a3d662e92f759e5acadd662892d7598424a5d663fe2e75985f8a9d663d02c7598a38a1d663b92fb598f85aed662ce6db598a0da6d661126eb598a49aad6611c67b60e5acc5c2d16b31f7379acc786d66b3089369ace8464292593598fdbb8d6786b2a35985dfb556386b3168341acc7a0dfab317d75eacc2c3dbab314234eacc2fa5dab316eb56acc59cd9ab30a7346acc5b1574b1f559907dad5664a0a8068eaacf1245fcb195598539b95662ee6a5598b39b15663ee685598b15be5662dd6b9598ab59750bb2b3144f4cacc7434149de959b4ebaa56782b2c9598b39a256617e6f1598b75ac566b5bed1598b11a45661516e159b693a856638862c38e0acc7c2d02b3091b48347f9663daebe598b07b796617d29e59fd2cbb9663a1aae598f0fb396700d28e598b39bd96614e6b6598f85b596614d69659848db996774b2a659907db19665c228659ca3482f7bf4b31e1f6e2c6e96613d6da598ef5a69663ae6ea598fb9aa9663a16ca598a05bf16314b315cb792cc2f2d64b317cb692cc59cd24b31d73712cc2dcd44b30a73612cc742d04b3080b7e2cc212578b3b8590a247716700d29c598b39bb16614e6ac598f85b316612368c59907dbd16720d2093eda2cc507da8b37cdf050f651662e92e459851288d5b48b351df37ed711662d360b86c22ce2ea5f0b31e1f542c6e1661002d8598a98a61661262e859846088a4b50b31fb7582c72166121a665ec42cc5b15e0b399690bc46c1679532d05984f2a41662bcae0598ef2a81662d8ac0598f2ba01663e1eff998587afe66281edf99f6cca7e66ef92ef99f9ccabe66381ecf998486a3e676362f7999bebade6698fed7998afba5e6638cae7998b02a9e662db2c799a06aa1e662f42fb99b95baee6616a2db998efca6e661686eb998511aae66910acb99a5e2a2e66ac1a4480f9ccc78156733e39969ccc766d2733159b5c4c78e6617f6a3998f63b0e6653a28399852ebf6663d26bd99bf6fb76667d629d998b599d303db33c09956ccc703d9b33090d46ccec6c5eb3337d75accdf91dab334c7f4accd6bfdcb3315f752ccc766d8b3315a742ccf3c65f333533f5ccccb285b33316054cccc5e85d3331e0f54ccc5a4d93330a9344ccdcadde333623d58ccc2d45a3330b4348ccc77ddc3331e5d50ccc7e8d83330b3d40ccc2ff5fd330ae35f4cc77e5bd3335fb4f4cc5055dd3317ed2f506ba661002ce998ba4a3a66121af699a75bada667a12d699a473a5a669d8ee69999e3a9a662a62c6998fa4a1a667d42fa998594aea669f6ada998490a6a663d02ea998568aaa66d1261e72e54cc2efd1533a099794cc5a0d65331e83694cc737d253317d7714cc2c3d45330c05614cc2fa5053398997e4cf72657933f4990e1f77266121a9c998a11bb26613d6ac99a240b32663ae68c999c069e603e933d8995a4cf94a5a9330bb34a4cf08c5c93358c7524cc5cbd89331d9b424cc5815f1338d295c4cd477cb3bdd899d5d4a6c63313317a1744ccfe2551330b61644cc29cd11331c3f784cc59cd61338181684cc5bad21331f3f704cc78342845a099f58c8583b81333be7404cd477d9e31ff198e609b03b7e331e0d6f8cd29bd3e336a3f778cc8a1d5e333ecb2d6f73c6757528f19e38cbdc663b36b719a05fb5c669f4697198e07b9c662c0aa7199e84857db8e335aff438ce99a5f6330a0f5d8cde83db6331c0f4d8cc781540d1eb19f08caac662f42cb19f98ca2c66180af9a8f98cc735d66330bb3698cf7465263317f9718ccac25463371ff618cc26ed063317c77e8cc2d5d7a3308a52baf774672ae29d199364bb46615aead19c0c0b34662dae8d19c28cbd4663b36b5198e83b54662f8e9519f48cb9466fb8ea519de94b14662baa0974c28cd631df233a6695c8cc275db2330bb34c8cf77055701e9198acdaa4661376c9198e83a24662f8ef119ae73ac4661282d119de94a446750621f38f08cdac0d8231a11984719fd8382330801408cf99a5fc33e9e95f0cc3005bc3315414f0cedfa5dc331cd7570cc2ecd9c33c231470ce55c5ec33c0315b0ce65a5ac331d574b0cc275dcc3358c7530cc766d8c33159b430cc5bedf43309415d0cfb065b43332a94d0cc7c2dd433148b550cc2a2d94331673450cc75cde4331f73590cc5bada4330beb490cc506dc4331e6b510cc5c6d84331493410cc224df8334e615e0cc594db8331e334e0cef0c41345ec198a24ab0661092cc1985aba306628e2f4198af8ad0672032d4198f85a50662916e4198545a90662ce6c4198eb9a10663ee6f8198b75ae06617d6d8198a0da60663cd6e8198b8daa0662926c8198449a20669cc2f0198b29ac0664132d0198f19af0c320331749700cd523d40331dc9600cc575d00331fa97ff4c2fc57fd317576ff4c71953fd317d977f4c7d155fd30be367f4d289d1fd3209b7bf4d9e9c3c51b7e985f4b1fa3afd317494bf4c7725cfd3169153f4c2b441461c7e98400a1fa62e92fbe985d9aefa78462dbe9ccb4a6fa62892ebe98424aafa61182cbe98a38a2fa78bd2f3e98b39acfa63e16d3e98535a4fa63b92e3e98534a8fa61462c3e98bf9a0fa63fe6fde98405af7a62816dde984b9a77a63ae6ede985b9ab7a63ee6cde98b65a37a61436f5e98be5ad7a63bd6d5e98a49a57a61126e5e9b5a8a97a69cc21f24e2f4c5d250bd30bf37cf4c28c573d30a696cf4c2b4533d358930ee47a7a61002a9e9c8f4b27a639ae) (ReplayFast.packedGroup 6 0x9f6efbcd477d3ef37ac10e077bde61312af7985f4b3de62d8a8f79e118bdde72ae2b779ccb4b5de70db29779c034b9de6d30ea779dd2cb1de79eb287798a24bede62ce6bb79fe74b6de614469b798b11bade614d6ab798a75b2de612368b79b5a8bcde696ceb379b4d09fd7ba6f30a5f49bcff5e5c6f3308751bce0de586f314b55f3c60de7eb72ae78febcc26257af30be96ebcd35fd3af3f57976bceba655af316c566bce40c51af3575f0ad77d5e6296ab579dc3c9e2fbaaf317a14abced9e5caf30a5f52bcf05e58af33f8942bcc29cdf2f31e735cbcc55cdb2f317734cbcd2f15d2f3331154bcd409592f3167344bcc25cde2f31d7358bcc7dcda2f3141b48bcc73adc2f31d1b50bcc55ac96cdc179fb3ca05e75cf2fe799843af9e7dcf2de798507a79e63a1a613ef73cf7d657b81ae798a27b39e6381e8e79a89f856bbecf39db91c086d9e6f41ed679b4eba59e67f12e679a6bfa99e614bec6798b07a19e61692fa798ea4ae9e6d2bada798ad7a69e6f042ea79de94aa9e61782519ce53cf22a514f39ed9793cc262564f30bbf693ce6f6524f30a5f713cc793d38f1a2798a27b09e7820282798f08ada03f8f3145f5e3cc7845b8f31d0d27bf671e72372ec798adfab1e6d606cc79c5dca31e63f6ef479f3dcad1e708f2d479dc3ca51e615aee4798be2a91e63a1ac4798f08beee308f3141f7c3cc78453771b879c43cb7d63b0f308014c3cc29cdd0f315f3543cc7c2d90f3d7e90f40621e6d3aef079dfdcac1e63fcad079907da41e61236e0798b8da81e62ce6c0798fb9a01e617e6ffb9854596b7b7f73e9596fdccfb2d3f731f0b77dcc2a2d5f736d2767dcc59cd1f731f737bdcc5bad6f73171b3ab875ee62f8a97b98f08b6ee3cf7317a153dcc5f158f73df5943dcc2dd5f7731e056ddc6eee62c42527eeddcd6b5c912d9bb98a0fbaee62f8aabb98f02b2ee6d0fe4896c5dcc7b5de773080159dceb6e5a773146149dcc2585c7731fb751dcc7a058773157341dcc75cdfb731d1b5edcc787dbb7320fb4edcdbf15db734cd535ea6b6e63f6ecdb98f0fa36e7d372f5b9caacad6e691ced5b9a75ba56e7b172e5b99f65a96e74572c5b9d79ca16e62ce6f9b98495ae6e6910ad9b98535a66e61236f2b8f4dcc7f95537320fb64dcc246d13731d1b78dcc59cd63731d7368dcc55cd457191b9d3ecb86e7c672a1b98bd0b06e72e7281b9f75cbfae63c22beb9856bb7ae704629eb9dc5c85b5bdd7382b9575cc57959d731de5475cff2e5ed73c6b95b5cfdce5ad737ac14b5cfa565cd73553f535cc78443bbdc6b9caaca1ae74572fab98b39aeae614d6dab9848da6ae7ee72eab9a473aaae75e72cab98495a2ae6910af2b98eb9acae613d6d2b98b11a4ae6eecae2b9a0a28577345730bf3615cc58ad5e7182b9d65cbf2e6f582bcb98f08b72e6aa7e9cb98adbbb2e6eabe0bb6d65cfdce599730bb3465cc5f15e9738f395a5cebf65a9737ac14a5cc566dc9735261525cc766d897358c7425cc7845f173d7a10bef6e2e6aa7e7ac0ec5cc200531731f0b745cc222d5173148b645cc2a2d11731673785cc25cd61731d73685cc7dcd2173162b705cc5bad41731c2b605cc79ad0173171b7f9cc56d57e732d276f9cc288d3e731d7d779cc74843c69af398edab3ce7e3b215b4c79ceaea4f581f739bd60adce63c22d739aa9fad1632e731683739cc7a0d4e730a53639cc2ddd0e7317d77d9ceb0e5767314236d9cc70fd367316eb759cc77ad56734c3f659cc59cd16731f73799cc7cfd66730a73699cc7c2d2673140b578c78ce62f8aa339fe1cb0ce702728339845bbf4e6393ebd398fabb74e71a729d3985babb4e768b2ad39b2b3b34e63c0a4566c69cc287dea735aff5a9cc766daa731fdb4a9cc741dca730b49529cc75258a73e939429ce24e5f2730bb35c9cf44e5b273141f4c9cd959d0481e93984f6aa4e6ec4ec939b4b08597312731cc5789cc25bd627336410557744e62a3e91398557b84e653dea1398bb8b04e69d760b1ec09cf58e5fc73ce395f1cd7d1dbc73ee394f1cfff643bbdee3985baab8e63c0a5ad6e71cc7814912d8e398ad7bd8e62edeb639e1648777bac7314b54b1ceb0e5cc73c839531cc7edd8c73f039431cd225df473ca395d1cff185b4731cc54d1cc5b5dd4731757551cf0b2416adca399e84a28e6f41ef239c91cac8e63b36d239ad7fa00e324731fdb711cc2d2544731d49611cc58150473248f3b447f0e61536bc39969bb70e66e069c398b4dbb0e611d26172d61cc5a0d98731e83461cc2ddde87317d75a1cc508da87316eb4a1cc27adc8731deb521cd120588731673421cc75cdf0731f735c1cc2585b0731f0b4c1cc24add073140b541cdfd543b69c8398fdba20e73fb2f039c81cac0e7f8c2d039ffec85b5b20737a0f701cc93854073ffd9601cd6b5d007316050b177ff66b5febfd98ecdb7f662b4eedd8cfecd225ddfb3cfd957ecc2ecce751cfd9a513a3f664d1ef7d985d9adf677852d7d9d5c0a5f66b38ae7d9a9b2b08a34fb317f963eccac250fb317c57decf8e6577b38d296decc766d17b19bd98506baf674cd2abd98ecdb2f662b36b3d8c5ecdeb05e7b34fa3244b6cf663daed3d98486a0f6327b3086571ecc587416d1a3d98fcfb0f663c22bba8c1ecc5f15fbb30a5f5eecc793d5bb1ddd98aa8a37633bb3177118a07b7663c0a66a6d6eced7659bb3714705ef637662fdaf5d9855285ea36bb30bdf6aecdcdfc47f595d98a0db97663836a5d9850db17662ce685d984b9be7663ae6b9d98539b67663e1699d98fb5ba7663fe6a9d984f5b2766b5be3010c4ecc7dc4d995f1d98400ac7662a62d1d9ff8c824c323b31ff370ecc522d43b308eb60ecc2bad03b309eb7f6ccad857db35adf6f6cc290cbcbd9ed9b330bd363ddb31dc50b376bb663b1eced98a0fa3b66c27e0a1efb6ce55c525b1b6d9dd6cb5b66116e96d98fabb9b662feea6d985f4b1b6728b286d98ae5beb670b028a58dd6cff365b5b3ead94d6cc771416adead98b07aab6617d2cad9f16ca2b671352))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa545854db1516288e8545ff22be5163b2ab94585cab65163f2a9945c0a2ba517c28aa94584a6b25162f0e89458fc3bc5161336b1458ecdb45162d8e9145859db9913c28b1c4950a2c7dc5828b33730516605162f8a7174ff22deb05e489be458a9db7916158ee644cf22c2f6ddc8b17db5722c7f6d9c8b169b4722c266dec8b1d9b5b22c70edac8b1d3b4b22c7b1dcc8bc6455322ccdcc28b9c6458fb8b77630c8b270b0a2e7e9163d26ba458f29b69162bda9a45baefba916163aaa458f14b29163d4a9708c522c2ab59451f2458be28dc83648ba0310bc3749163eb6924585638d303c48b0a9b5122c566d848b169b4122c766df88b1f5b5e22c58edb88b1cb14e22fd8141561ec45854dab1164122d300e622c58143a5d8c458e21aea13e88b1fff5a22c50fda88b147f4a22c26b42afde4458f2ea91163d86ecf8e222e21e5088b69d71c087e116155a1e56dc22c2435b08ba8454c22c5f15d08b0aad0b076a116155ac8458f6ba2116f562f045b1638583b608b148b6822cfb2d23b19045cd42b8117d50a7f4ad022c5c34be61c0458506a01163f6eb878ffc2c704d7f0bd7856fc2c5fe53f0b0c0577c2d0b7d2f09af858b8ab3e165c028f8596fd9bf6bef0b0b575bc2c7714a9c9d785f6c2a9e132f0b878573c2c26257b81a785c3c2b1e1613128120c3c2fce15f70b1d9b5dc2c58edb70b1ec74dc2c219dd70b2e0155c2d631d970b0a5d45c2d5cfc9b0df3858f2eace162b36d3858e83a4e162f8ee385de94a8e176482c3858f3aa0e1612eafd85a6c3af6163daadd8584ea998fb3b0b3f894aec7b616141aad858e86b3617dd0a8d858f02bd616177eb5858adfb561685be9585acc1b96163f6ea5858f0fb161710f28585ed42be6167f12b985ebdc8583bb30b65a70a5c666161376e9858be3aa616f042c985de949969b130b163b78c2c2fed630b1ec768c2c219d230b1c9570c2da305430b0b2560c2c78a5030b08157f42c7ea57d0b0b1d6f42c51953d0b16333aef7ba162e2aae85844ab3a165c028e858433bda1628ceb6858ecdb5a162f3696858be3b9a163cbaa685bc10b1a177a52bff8c342c275df50bea850f2b6ea162eda2c88ed42c787cd3ad9a858b8a9fc9bd50b17155542cb805950b17a74542c219de50b1c675942c5a6da50b1d9b4942c216cdabde2858acda8a16dcbefc38e142f29e5050b09b37e42c5855790b15156e42c5c55390b08957642cb805590b1c736642c7ecd190b14737a42ca18d690b17a76a42c7e9d290b08677242c719d490b169b6242c266d090b1d9b7c42c216d710b0bdb6c42c5aed310b087b7442c241d510b1e276442c229d110b1cbb7842c79ed610b0afb6842c566d210b17c77042c24ed410bc6056042c2835010bce057f82c20c57e0b0c056f82c24353e0b1e0d7782fd4155e0bbba96782c7edd1e0b15bf7b82c793d6e0bc7056b82c73152e0b16c57382de2fd4e0b8e390e0771c16177e8705f582bec163c3ebb05cab8b6c167f129b05eaecb39e3d60baed95582e65a5960b95714582e4c15e60b09895982d44fda60bb0610ad764c163cbae305eaeca8c16381ec305c818a0c1617d2fd05e7acaf4161092dd05f814a74162edeed058af8ab4162db2cd058fa2a3416b1421d38fa82c5e856a0bf9056a82c793d2a0b51df05ef794161002a505e018b14163d028505ff74a45a3f20b1e5d5c82c7655b20b0b954c82c7e55d20b17ef5482c737d920b09df4482c7f75e20b1f9f5882e8f65a20b145f4882c51d5c20b140f5082c24e5820b16c54082c2fa5fc0b99695f02c5125bc0b09af4f02c21c5dc0bbfd15702c598c2b09ce05ccfca381743f2b604fb02c5aa494e1b605cb02b58167d221ed6cb02de2fdcc0b1ed75302fc4a417bdc605d402a18161246fa058a91ae81628a6da058e29a681629eeea058ae7aa81613beca058eaea281611baf2058ac9ac8162f26d2058e89a48162836e205850da88162ce6c2058eb9a081614e6fc058f85af01629d6dc058ff9a701613d6ec05fa02ab016106ecc05f894a30175252163efa02c3015680b3ecb6a02db01d280b95d97202c58fd480b17a16202cfe25080b1f0f7c02ef4a5700b0b496c02fff25300b08b97402c8085e611a8058fdba7fe3900b16c54402c2fa5e00b5c3f5802f8fe5a00ba2b94802c81d5c00b0a235002c588d800b16734002d957dfff30a6b36346ffe63d32dff984cc9672b3ff3fdf977fcc5a0d5ff31e8367fcc294d1ff30acf7bfcc737d6ff31fc36bfcc5bad2ff309eb73fcc59cd4ff31d7363fcc29cd0ff31f0b7dfcc286d77f3c3f96dfcc20c537f30c0575fccfb2d57f3ac3965fcc70fd17f3e3f979fcc2c3d67f3714769fcda5cd27f35bdd310378fe62d8aa3f99fc4ae96387f317d741fcfc4a5da51fdf9f4fcaf7e63ff2ddf98602a77e733f2edf9e2fcab7e71bf2cdf9e51487b5b1bf30a2f7afcc513d6bf30ad76afccfa452bf3763172fcd4d7d4bf3170d2837717e6296a85f9ecfcbe7e62aaeb9f9ca308c21bb3f351df667c667e7e3f21e5cf4fcc797553f3f8f964fcf93e513f3e1f978fcc765563f30b9568fcc735d23f3f1295054787e7fdf2a1f98aabb07e7e25281f9ca30935fbfdf396f95f7cc5e85bdf351df4f7cf5be5ddf3ca29577ce08c59df3f6f9477cdeb043cadf6f98b62adbe768a297d8eb7ccfa4415ad96f9ed7cb9be61312a6f9a89fb1be616ae86f9f894bebe75cf2baf98f86a4183b5f38af94d7cc795dd5f3f129557cc703d95f31f0d3c5f62be62d8af2f9cab8acbe732d2d2f9b51fa4be66552e2f9ce7ca8be6296ac2f99364a0be6e58efcf9af47af3e6b38adcf9a16a95ad339f3acf905ef7b3e639fa0ac2d67cd0b7cf17dccf9bc5fa33e63e1af4f9bc10ad3e77a52d4f9845ca53e6b4de1d56f27cc763d49f317ef627cc7d5d09f3f1294e947e3e761f2b8f98ec7b63e62fde98f9c47cba3e62feea8f985f4b23e62d8ac6d8c47cdeb05e1f3513f05576c3e7aaf2d0f9c43ca43e7a6f2e0f9852fa83e7def2c0f9fadca03e770f2ff79efbcafde744f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca658fd2a29963b92f2658b29ac9961322d2658e21a499629da0af4f132cf32d44cbdf596132f8a1504cb5aff7e32c766d78cb1fdb6e32c26ed38cb5b717f407b1961002ac658ba4b319638da8c65851fbd1963f3eb4658a8bb51963c7e94658ad7b9196e882a4658452b11962d3284658ecdbe1962f76b8658e3db61961572986585dcba1962f72a8658548b21963f0688658f18bc1963846b0658e10b419611a29065a91f87723c0cb78bf59cc681961002c0658ba4a0196102affa5fbd2afe9611a2dfa58fa8a7e963b92efa58abaabe963d02cfa58e54a3e963e827e74fbd2c20056f4b1e316bd2cfe052f4b1e915ddc79e961326a7a58b51b1e96f30e1464c3d2d2a4df74b8ba55dd2c5aedb74b15bb4dd2c5a6dd74b179b55d2c2a6d974b083b308662e963cbaf3a5a469ace96eba214b8e9d2c8085a61193a584ae8530bc74b655351d2c2ecd874b1e0324b160e963e6a0a2cfed2c7afd7b4bb5a56ed2c71cd3b4b160576d2dcf5d5b4b652766d2d778d1b4b0b497ad2da574175db5a58f01b5697850a95a5c822b96962c0a4896d2d2c2c5d8b4b091f42d2c76fdf34b86a55cd2faa15b34bdea54cd2c2095d34b4edf64d26a69614e6b044e4d2d323d134b44df78d2deb7d634b1d9b68d2c2fed234b0b4770d2c219d434bb6a560d2cdc85034b89257f52d463d7d4b1505475277a963c069ea58be2b38e3dd4b09ed6e626ba962f8acea58a829225b1d4b44df7b52e7494f5bdb6a585edb5a96287696a58b4db9a9610b6a6a58ee3b1a96174e7e56c352e3c95f54bdaa55d52eb0945c01daa58be2a6a97454ad2a4f552dd99d554bc8a56552c7a6d154b159b7952d4985654b1d1d6f9274a96f58292a58e08b8a973a4a159ad152c27b5854b7ac14152c2a6df94b159b5e52c5a6db94b1d9b4e52c2b1dd94b145d5652c2c75994b1d1d4652c7a4de94b163b5a52c2ceda94b08674a52de0fdc94b1e295252c534d894b1f714252fe915f14b1ef55c52deb05b14b0a9b4c52c5a6dd14b0bdb5452c2e1cc78dc8a58f49a2296eccef0a5854dac2962b36d0a5a930a42962d36e0a58ecda82962e62c0a58a9da02962c76ff258433afc97f48a14d2ef92c266d3e4b1d9b7792c2cc55e4b1f3b6792c88457a498f25f592bdc96299eb7258f67b5c962a9e972585d9b9c963c06a7258b96b1c97046287258e27bec97124abb25844ab6c963f669b258a39a4493d64bcb255592f13151a49cb25d992a2c97a64af325b983a3493664b6307469274c97064a932584d9b8c96112aa3258fd9b0c9628e6be24c192e2495fa4b1c1156926f4962c76dd258f63a19133a4b1d9b7692c7b0cf11dad25fa92b3497784a1d3ec692c780d8509f5258f01ad496eabed525d262a549651eee525e222a94967d0ec5258535a14963cd6f9258ab5ae4962ce6d9258eb9a64963ee6e92585f9aa4962916c9258bb9ac493124b0b757892c27b59849b1259c08abc63a24bcfc90feb644963d26e125c092a84977c4ac1258ac7a7093024b1e937f12c7fbd3849be25cf12b7896123eea84cf12c7a4ddc4b17a15712ec8959c4b14254712c7495ec4b14b75b12c5a7dac4b1d9f4b12c5c7dcc4b1e035312c5cb58c4bfa254312f3f2411adfa259270ae896fc12da25a75ba6896105eea258ab7aa89616a2ca25d3e4a2896f582f225b458879eb644bec250f4974896152a9225850bb88962f1ea225840fb089616be8225856fbf0962abebc258f01b70962e5ac284ce12faa15d84b14d35612d209c10cdcc25e9e2a30963ffaf425ea12ad0963c06f9c4ea12c5c5d284b1dbf7212c297d484b1e036212e2f15084bb8257c12d15fc107db825e1e2b6096122e98258e0fba0962f3ea8258adbb20962c7e88258e1fbc096283eb0258427b4097b98a9025856bb80962f8aa025a1dfb009614d680258f35bff162ce6bfc58eb9b7f1617e69fc58a45bbf167d96afc5dbe2b3f17beb28fc594e8bdf17798ac2c4dbe2c5e85af8b7ac14be2fb005cf8b0a9b53e2c566d8f8b2c2743e2c28bdf78b169b5de2c766db78b153b4de2c2b1dd78b163b55e2f1915978b5a8f0a2e62f16289ef3c5ecacacf163c227f3ee9e2c2c5d278b1ebf71e2c5c5d478b091f7ae270f163a1a83c58b2ebf716158ebdc58f63b77162d369dc58ecdbb7161536adc58ee3b37163a0e8dc5b8a3924fbeb8b1e5d5ae2f8b15ab8bcac54ae2fe715cb8b89c552e2c76558b8b0b9542e2ff1e43f3df9c58f2eae7163d26d9c58b91a67161146e9c58f1faa716867ec9c58e86ac913138be1c578e2f4715638b15cf60e274717838a91c5ed62858fbc38b1e1950e2f1b14109dc1c58f2ea0717358afec58b1bafb163b1edec58fc7a7b163f02eec58b1eabb16289ecec5ecaca3b1639aaf6c594e8adb163b36d6c58f03a5b1744f2e6c58aaba9b16116abf28e362c74350d8b4c3f7d62ca745758b1d9b48e876b16987e82d8cd62c5f15d58b0bdf5562c7435b251cac58f2ea2b163d26f2c58ac1acb161706d2c5851fa4b163a1ab030f162c76fd458b164f7e6270b16aa7e82c5bd60888dbf98b1c5f6a626f3163b36e938ee62c5c35398bd1297662e1315598b1d9b6662e7b45198b1fdb7a62c7455698be93905a4753162f7ee4c4ca62f116439f5e4c5a583b0a13498b172d053b713162e5a0b1ec262c5c35f18b76675c62d1f8c2cb9d8c5cf22a6317aa8ae8c58e1daa3161476c8c58b1da23161276f0c58b4dac3161336d0c58ecda431610b6e0c585c3a8316158ec0c5857da0316388eff458b53afd162b36df458ebda7d1638ceef458b2eabd1628bacf458506a3d162e1af7458e86add163a3ad745d3a2a5d162f8ae745852f8dc834e8b7ac163a2c79750e8b1e937da2c2a55768b1d956da2c2e55368b1f9575a2c285d568b16b765a2c5e3d168b1cdf79a2c2b7d668b09df69a2c577d268b0a3d71a2c735d468b1f9f61a2c2535068b1e4d7ea2c534d7a8b0c056ea2c59253a8b1c4976a2c73c55a8b1da366a2c78b51a8b0b057aa2c7f8d6a8b7e8f15ef755163cba9545df22b95162d36) (ReplayFast.packedGroup 6 0x9055848db815629e6a05584f9b0156135680558fb5bfe563fe6bf9585e5b7e5638969f958e5cbbe57c32aaf958b19b3e5613268f9585b1bde572b2ab795eecab5e562bba9795e9cab9e564142a7958461b1e563f4a8795a1e8bee561046bb9594c5b6e5628629b958468bae563862ab958a5eb2e56117a8b958f40bce565abab3958b3887b03a72b080149cac57ddc72bcd9551cac2fdd872b0ba541cac7415fb2b24d75ecae98a4d04ddd9584aea7656760aed95bdfcab6563c1a0a42e6cac71951b2bb4957acac766d6b2b08676acacb804f74195958400b965642aea595b146b1656a64e85959ed3be6561472b995df8cb66570cd29995c8caba6561802a995c878b26562a428995c60abc6563d46b1958b5eb4656f78a0a30c8caf06541001e1958b29a865639a6fe94e0cac7a05032b2da76c3c7fa57852abe9585fbb7a566be29e958e82bba563beeae95fd4ab3a56134a8e958ad2bda562beeb695c34ab5a563f6696959700b9a57112aa6958433b1a563b36a458c34afca55d529fa958ba4aea56102ada958a22a6a562e4a36e6f54ac2695552b1da5654adfea5152b17a16c3c7ca561002b2958f04b4a57e65292958a22b8a563e42a29585b29700b852b1e93414aed255f92b1d9b5e4ac2fedb92b08674e4acb805d92b14d3564ac5995992b1c95464ac22943bedf495b5a887733692b159b6a4ad477d330994958400b9257850aa495ccb4b12572ae28495b4c3be2562f5ab8958ad6b62567f129895f282ba2563f7ea8958404b22578fd21e80c44ac7a4de12b0a9b584ac566da12b169b484ac766dc12b15fb504ac219d812b2e013ea060257e2521cd6ff8ac5b157e2b95716f8ac5b15de299f15f8948295bde2b26c95a286bc56b97ecf158f2ea3c562b36f7158fedadc561376d7158b7da5c562f8ee7159715a9c57d62ac715ecc2a1c561112fb158aecaec5615fadb159444a6c5675aa1e48f58ac7975562b159b658ac26ed162b17c7798acb8ad662bd985698ac2cf5262b15d9172078c562c3a1732d18af8e65862be285418ac766dfa2b1fdb5e8ac2aedba2b09bb4e8ac5f1dda2b8829568affa059a2b0b49468ac22e5ea2bd98569d26d456283ed515dff287d5b2a2b0801728ac28054a2b1501628ac23844d2185158e3cbe457b22ab915d4f2b3793b22b1cc54c8ac5dbdd22b15af548ac7195922b08a56e1462457422af115bbebac45613aed115fc22a4457a54ae11584f6b6313422b48970b07704562b3681159f489a6c3fc2b1e035f0ad06ed8509de158f01a7857850aee158556ab856295ace1584eba38563c1ef6158e08ab0536c2ba5a50b0775856120a1478cb0ac56ddcc2b090d530ae96958c2b14ad0a3b61856f582fa158acdae856a4c2da158ecda685610ceea159700aa856b18e7f4ae50ac7a4d142b0bb1790ac5ec5642b1db7690ac2d25242b2237710ace62d442be7c9610ac2f6d042b14ad7e0ac5cb5782b169b6e0ac71dd382b1677760ac5e9dba51ac15d752b3057208ac284c60ac2005e82b1e815a0ac5e45a82b15210518650562f220a30f20ac771d482b17c7620ac7f1d082b169b7c0ac766d702b085b6c0ac7d6d302b163b740ac7e6cd481a8158400b205617d28815b4c3bc056c8ce1448d80ac3015a02b0be97e2c64057002ae01585a4a8056a31ec015c3d29ba3b002b0bdb7ff2ec7941075bfe58b0caa4a3bfcb1409183b67f97ff0ac284f7f2c780d1489afe585d9b3f963c068fe5caacbdf970462c804dbf2c2005afcb1521118b65f962fe20b68f3f2effe43cb9a7e5ddf2b1f96826287e5b4ebbef967f12e958ddf2c29adb7cb1e6b4df2c55add7cb167355f2c75cd97cb1f7345f2c2fcde7cb148b59f2c5dcd5bc9d3e58a72a4f963dcae3e58ef2a8f9641f6c3e59e8ba0f963a36fde58b8daf7963ae6dde58fb9a77962ae6ede58545ab7967f125adee6f2ed7951bcb1ddf7af2f7d65c0c9b5e5c16cb5796145e95e5b4d8b97963b36a5e5efac96bfb8bcb1e5d42f2c7655f3cb0b955cf2c2d7db3cb0adf4cf2c517dd3cbdc790fcf6a79616eac9e5f6b2a279614bef1e58b8ba879363cb169b68f2c5e6d23cb1dc770f2c56ed1749a1e58f5fb07963c5e81e5f4b2bfb96d362bee58ecdb7b962eb69ee58b1dbbb961176aee584bdb3b9617f68ee585a3bdb96298eb6e58f63b5b9610ce96e58edfb9b974ecaa6e5c584b1b97e9ca86e58bdfbeb963d26bae5f032b6b9779ca9ae5bdd0bab96392aaae58f29b2b96154a8ae58f5cbcb962d72b2e5a21fb4b963c5292e5b855b8b96faeaa2e58a5cb0b96393a82e58b5dbf3964bde2de0de72c5055b9cb09654e72c7995d9cb7b275672c78a599cb75034672e1e94a2d5f4e58ba4ad3963d26d4e58bdfa53968262e4e58535a93962cd6c4e58f35a13962ad6f8e58b39ae39612e6d8e58eb9a63963ee6e8e58b75aa3961096c8e58a65a23963a36f0e58bb9ac396b5bed0e5dbb2a4396134ae0e584b2a83963ccac0e5a2d3a039629a6ff658f14afd9639a6df658494a7d962ca6ef658ee4abd962ec6cf65a493a3d973eb2f765918b829136ecb7ba16bb2f1d952ecb163373b2c2d0c9f4da765a53f8522b8ecb15f943b2c7be5f6cb1c955db2d2bc5b6cb0b514db2c5a85d6cb0aa555b2c5da596cb14e945b2c78c5e6cb1d4959b2c5175a6cb0a9149b2c2f6dc6cb792b51b2df5d45bc1c365854da0d963f36fd658b4daf59610b6dd658b5da75963f8e8ba4f6b2c7b0d5acb0a2f66b2c28fd1acb083f7ab2c7e7d6acb15176ab2c78fd2acb882972b2c766d4acb1e8762b2c219d0acb2e017cb2c5235c731b9658e3cb65964b0e9965d4b2ba59686fe0bf2d4b2d04c592cb5d7f44b2fb005e2cb0a6b58b2c59ada2cb1e6b48b2c55adc2cb167350b2c25cd82cb1d7340b2c7dcdfccb15cb5f32c7cadbccb16eb4f32c77cddccb1d4b5732c792d9ccb172b4732c746deccb17735b32c72e5accbec654b32f6995cccbd6015332c28fd8ccb083f4332c7e7df4cb15175d32c78fdc4c9da658ba4a699740caea658abaaa9962f4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3b58538bfba3476b4e870ab570ed61766d2b4c1dac2a6dfb6b60755edac7525bb6b0b494edafb115db6b089571226b6d610bacdb58a4a87e731b6b0ac77adac5a6d6b6b0a9b28ef756d638be95b5ecdab96d63c32a5b58f1bb16d62b1e85b58bc7be6d7356ab9b5d95aa0603b36b0a5f64da666d62c221cd6f4dac7844386da9b58f0887fdb936b091f50da626d61002f1b58456ac6d732d2d1b5cab8a46d6d30ee1b59fc4aa253436b1e4f60daf6ad5036b08775d5a7fad61002beb58ba4b7ad780629eb58a24bbad7af220848d75ac7c2d9d6b148b475ac59cded6b1d735b5ac5badad6b141b4b5ac79adcd6b0893535ac524d8d6b1ea3435ad3985f56ba2290aee6ead6162ef2b4ed5ac21dd356b753f755ac5255556b9021655ac766d156b159b28ef7cad73fcab2b58f8ab8603a56b1cad495ae26a5c56b1cad515ae55c5ca09c2b58a39a0ad65c02fcb58eceaf2d62f4edcb58b4da72d617b6ecb585c3ab2d6114eccb585a4a32d63c9af4b58e788798b696bbe350b1d752d61432160eca5ac54b5c96b1c6d525ae65a5896b9571425ae62d5f16be1355c5ac223db16b1ce7445a662d617d2e8b59f65aa2d6e262c8b5abe0af0d3116b152d785ac5eb5616b15ad685ac71b5216b9969705ae55c5416bff35605ac7d9d016be135051b7fcd61002bf358ba4b7cd7ea6a9f358e88bbcd61622af358b88b3cd62dce8f35840bbdcd6142eb7358a73b5cd63e2e97358a4bb9cd63c0aa735e6b8b1cd75c6a87358a0dbecd61436bb35858ab6cd66b429b358b39bacd63ae6ab358e1db2cd62c768b358aa5bccd63fe6b3358b4db4cd63b3693358518b8cd62d76a3358acdb0cd62f8e83358bd0bf4d7692abd35de94b74d7ff929d358bf3bb4d61172ad3584f3b34d628b28d358ad28fe03ea6be1355a9ac7fddaa6b140f4a9ac27ddca6b1e05529ae48d58a6b0b15429acd685f26b1c3b5c9ac58edb26b1e3b4c9ac5a6dd26b1d9b549ac5e6d926b16bb449ac566de26b17c7589ad477da26bbd29489af9f942971e1358400a84d6d30ec1359fc4a04d7ca0afe35d44a9b8c37c6b1d9b37ed778d65c029e358433bb8d63b36b494d71af68d59c6b0b17471ac593dec6b08015b1ae65a5ac6b95714b1af0a15cc6b6987531acfe258c6be505431ae9955f46b7a615d1aea2543fbdda35858bb28d3346b140934137a8d63d26aa35a7e6ad253946b164f4a4a628d65c02f235f542ac8d610ced2359b8a9c51b246b9c35711ac5f15446b1dc50efb708d7786a82358e36bf0d6175a1fdede1ac703db86b15ad0487670d610eeec358400ab0d62c9ecc35e142a30d732d2f435cab8ad0d744aad435d32aa50d63f3ee4358e07a90d610dac43585d6a10d65396f8358fefae0d6e3b6d835abe0a60d79ae2e8359f65aa0d62836c8358e0da20d61436f0358b0dac0d62ce6d03584b9a40d63ae6e03585b9a80d639e6c0358af9a00d62c16ffd584c5aff563f16dfd58b25a7f562a96efd585a5abf561196cfd58a15a3f561656f7d58e55adf562b56d7d58a35a5f5614d6e7d585b5a9f5629d6c7d5848da1f562936fbd58a79aef5613e6dbd58505a6f563d16ebd58bc5aaf562d96cbd58415a2f561156f3d584d5acf5610d6d3d58eb5a4f563ed6e3d5844da8f563fe6c3d585e5a0f562956fdd58b79af7563896ddd58a95a77563972edd5cacaab75736aacdd5e56aa37563d02f5d5e2eaad7561326d5d585b1a5757bb2ae5d58aeea97563d46ed54e2eac5d250bab16537ceaea75573ab1dc96ceac5c9533ab08ed74eac5a44e4fda9d58ba4b27563e9289d5e36abc7574daab1d58aeeb47563ec691d5fb6ab87561046a1d58ae9b0756102a81d584d2bfb563b4abed58bb7b7b562b5e9ed58452bbb575e2aaed58ecdb3b5617f68ed584338ec53edab0b7d5b6ac75f5adabe6d54b6ad7d45e929e6d5854c9cd434dab095d108b71b562f4a86d58468beb564a9abad5955bb6b5612ba9ad58e82bab5639b2aad58a71bea5395ab0801456ac5d25e5ab1421596ac3005a5ab8f55496ac594dc5ab16a3516aea35585ab1f49416ac5d45f9ab0a095e6adb505b9ab1e0d4e6aef555d9ab1621566ac788599abf4d5466ac5e947f01f4d5ca6aad3563ec6d4d5908b8577329ab1749726ac773549ab1d69626ad7d4509ab9f597c6ac726571ab1dd36c6ac574d31ab5891746ae4e941045a8d58ba4b23563b9288d58b92bc35611dab0d5c622b435617a690d58421b83562bbaa0d58faab03563ec680d5851abfd56171abf55cfaab7d5673c2eb00cfaac2005deab1dc357aacea2d9eab0b210a7e63d562e92f7558b19add561326d75585b1a5d5756aae755f5aaa9d56145ec755ddaaa1d563b92fb558494b2d5376ab17516daac282527b19b558506b8183d6ab1f5121e86ad563c124126e5aac5dbd16ab1c6579aac56bd66ab08a569aaebc5526ab889571aac766d46ab7ac161aac250506ab7ba17eaadb804496dbd558ba4b75563e929d558ba8a5053daab080156aac5d259aab1fff46aac7a05eaabba555aaac2d55aaab14d94aaac28bdcaabc65552aac5dbd8aab1c6542aae3955f2ab1e0d5caaea555b2ab17414caac2b05d2abc2d16c3c6a5563d7ac9558ee1a2557a2aaf155ec3cac55610cae314e8aac200522ab174970aac5e8542ab0b4160aac513502ab15af7f2ad6b857cab74416f2adfea53cab1f49772ac24a55cab1d9b672ac58ecc5cd8e558511bd956a342b6558e99b59562c6a9655840ab995689f21dccd32ac24355fb1c65585d2a1956148afa55b27c8205374ab3d096d2ac828534ab08c3752ad0f4554ab1c0f652ac208d14ab1431792ac234564ab1c31692aca72d24ab14bd712ac22f5e729a2558a5ab095610028255e142bf1572ae2bc558e36b71562b5a9c558a07bb156e262ac558487b3156e3b68c55abe0bd1579ae2b4559f65b5156283694558e0db91561436a4558b0db11562ce6845584b9be1563ae6b85585b9b61562be698558fc5ba1562c96a8558aa5b2156169688558465bc1562b56b0558a35b415614d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e8d858cbba362d9eae8d841eb3a362c7a8e8d8527bda36391eb68d8be2b5a36b5fe968d8b02b9a363b3677ced346c79758d1b17c54346faa35f51b9a8d5d46c2c65b51b16cf18a866a374b4afb0cf546c275d551b155762d272a37a41a8a8d8be2bca37a91ab28de142b4a3610da928d85d6b8a363daea28dd32ab0a36398a828dfa46bf237211abc8d91a7b7237a61a9c8d9343bb23629deac8d8bd7b3236140a8c8de786ad7d3e91b094f5a46ecc343a9dd48d8f2ea52363d26e48d8ec1a92363faec48d97efa12366b0ef88dd32aae236140ad88d8af2a6236398ae88d84f7aa23665a2c88d8e32a22361522f08d98efac2362f42d08da473854c3211bc2857046c2eb5411b15d76046cd61d011ba6557f86c54bd7e1b1cc56f86c58153e1b1cef7786c7ebd5e1bbef56786db97d5e298f0d8486bdc372e1ab70d8a96b5c37a41a32f0cb86c793dce1b1dbf5386f0a158e1b9b0d4386e41157089fb0def0aaec3614fedb0d8a56b4493361b1dbf7586f0a15561b8b0d6586c704451ed8b0da930bcc36ecce1ed6d986cc23da61b5d014986c9bbdc61b623d5186d3a05861b71810b1160c36141afd0d858baf4362f7edd0d8edfa74375c1aed0d8b8aab4365c02cd0d85cea34363b3af50d8bd3ad4363f4ed50d8433a543638cee50de142a94362d36c50d84cda14363b36f90d842dae436295ad90d85c3a6436388ee90d8acdaa4361276c90dff06a24363cbaf10d8ecaac436172ad10d8fcaa44363fbae10de912a84363cbec10d84a6a0437c28ac2b4ff06f78357c1b1e4f42d277836fe969e0d84a7bb836f5829a84d706c787d9c1b1e4f7306638362b76f60d8ecdad8362f36d60d8b1da583610767174f306c297d9419a60d849d9c5d38c1b15fb4306f683417f5fa0d8563ae8363d8eda0d8b4da68363b36ea0d8e1daa8363fb67174e506ffbd5141b152d7906f4835641b17c54906748361062cfc8c906c7eddc41b1e055f7a68836398ac20d8bb7a0837981a15aefe06cb805781b90456e06de59c10cd9c0dae38bb036bf82ac0da338878a3981b1ebf4606fcdd5e81b0bb35a06c2c5da81b9ff54a06c5ba5c81b16195206c2865881b0bdf4206c780df01b164f5c06f4035b01b1edd4c06c514dd01b14f75406c7575901b15934406c20dde01b1f0f5806c5b1506e9d00df006a403759ea080ef006e0035401bac396006c2ab4161d800df422bffd7f8c2bff58b07b7fd62d8afdf4cffafcbd5dfeb86f557fac593d9feb0bdf47fac780defebd3f55bfac7b75afeb09234bfac548dcfeb14f753fac75758feb08dd43fac564df7eb17935dfac20ddb7eba2f54dfac744dd7eb141b55fac286d97eb7c8145fac59cde7eb1d7359fac25855349d3f58e2fa4fd76beae3f584c4a8fd62d8ac3f58556a0fd7f8c2fdf5f6faaf7d74caaddf5ff8aa77d6ee0af6f8f6fac20055beb174966fac7ac51beb09b17afaf216414adb5f5d0fab57d614ae95f58e1bb97d7c3eaa5f5fe30b17d738f285f585dbbe7d610dab9f585d6b67d75e2a99f58ecdba7d62c76a9f5859db27d617f689f58452bc7d7a3eab1f5ceec87253a3eb08a548faf7764884de1f58a96a585343eb160f60faefbd503eb152d7f7af1695fc29bef5a06ab7bd738f29ef58bd0bbbd610daaef585d6b3bd691ce8ef5caacbdbd74deab6f58aebb5bd613ae96f59fe3b9bd70b72162ad37ae48d58deb15e552dc61bd615bafaf58b6eaebd6387edaf5f1d2a6bd63c06eaf5d61caabd62a5acaf58556a2bd78b4a0b0ef97ac20c565eb15bf697ac593d25ebccf5717ac2efd79e9a2f58a96b0bd6155a82f5b6a9bf3d74b4a1f0ede7afd3d5b9ebacf54e7ac203dd9eb1c1137926b3d6155a6ddee67ac58fd19eb179f7a7af53d417bdb4f5cbbaa13d3a9eb1e034a7afbf95c9ebcfc9527ac54b589ebb6156f0a613d6114af8f58b4cae3d736ead8f58e4aa63d614cae8f5ffbaaa3d67d22c8f5854da23d62b36f0f58b4dac3d63b36d0f5843da43d62c76e0f58bdda83d63c52c0f5855ca03d638a2bc08ffbac52e57eeb56a16fbac5aed3eeb1ebb77bac78a55eeb169b67bac266d1eeb1c517bbac2eed6eeb147b6bbac2ae5781197758afdb9dd617f6a7758b4db1dd63b368775854dbedd63b8ebb7584ddb6dd67d22d984cdbac7194ef41eb758452aadd6ff52cb758e4aa2dd75eb27ac0f9baed25566eb1d9b69bac58ed26eb17bb71bac71ed46eb0bfb61bacd685bae98375b7a9bf5d62836bd7594d2a7613baeb1e934ebac2295daeb169956bac72559aebea3546bac7195eaeb0a655abac2ae5aaeb1e294abac5ee5caeb0bb952bac5aa58aebe27542bac5f4df2eb15855cbaef4a5b2eb52750bbd665d762eae9758e4aaa5d7d46ac9758532a25d63c52f1758ff6bc9d362eb1e9368bac529522eb1ca570bac78a542eb35d160bac7c3502ebbfe57f3ac58457ceb1cb16f3ac5b453ceb0ab1773ac71755ceb17ad673ac56b51ceb792b7b3affed56cebefb56b3ac77d52ceb1e9b733ac7e6d4ceb169b633ac266d0ceb085b7d3ac5aed74eb09076d3ac581d34eb1fc7753aef4a554eb0a75653ac22e514eb1dd9045a7c9d63e1ab275dff2b49d638ba92758ad6945abc4eb1e93513ac5a6584eb0bb9413ac5ee5f8eb16a95e3ac5f4db8eb15854e3ac5dedd8eb1f7b563ac5a6d98eb099b463ac2a6de8eb1ebb5a3ad477cf9a1d475f23aa336328eb33552098791d68262a47599aa85e2388eb1ebf1ad0611d67f12a814fc3ac216d70eb1fc75e94761d6655298758456ba1d63e16a8758b39b21d6283688758a49bc1d61126b07585b1b41d63ec64c60c83ac22b5c0eb3f89503ada61d80eba9d1403aea9a4494dffb58a6dafed62c76dfb58e58a7ed70f0248caf7dac72c55f6bfe31246573ed6123ef7b4c7dac7ff53fc9f7b5ebdaaded63e2ab980ebdaf9ed52f6b457f40c079ed6112ab980d3dac59ed8f6b1e7b43dac5a6df76b099b5ddac28eda489dbb58e56a6ed68262ebb58535aaed62ad6cbb58b39a2ed63ee6f3b58485aced62ee6d3b59fc4a4ed62892) (ReplayFast.packedGroup 6 0x163b5e56c2fedb95b0b474e56c7b1dd95bc365480a6b2b6162eccad8a1ca32b7fe5af4ad856bad2b62b6ed4ad8602a52b61766e4ada098a92b63cd6c4adc28aa12b63ae6f8ad8a458fb2b715b17bf6c56e42b5315b0a957456c7e3d515b91296456d0f7d115b085f7856c5e7d615b160d381f742b7fe5a0916c856c793dc15b0a5f5056d0f7d815bff2d4056d37042b5dff2d8a5aa8cb37e5b77a7311877cb696069f2deb0abbcb63b36af2d8a3db3cb613768f2d84cdbdcb63a72b72d846db5cb63bf6972d8f98b9cb615f21c94d396cb8058e5bfad158a661cb61562fb2db5a0aecb62b529c0ced96c5855365b2e017596c7ecd565b88956596c219d165b3e9164147ccb63fcab32d9f65b4cb66c0e3b26c996c5315c65bd7cd54e868cb63826c32d85d9a0cb63c06fd2d8b27af4b63ffedd2dcd16a74b63c46ed2d8491ab4b62a46cd2d8a29a34b638a6f52d8fcbad4b628aed52d8a7ba54b615eee52d8ae7a94b63b3ec52d84efa14b615fef92d8bffae4b63abad92d846ea64b62b26e92d8bc9aa4b62bfec92ddf16a24b63e1ef12d850cac4b7025ad12d841ba44b7e252e12d8a96a84b6e60ec12df4169b54b025b0c057f16c2435b7e9be2d8b62b78b6155a9e2d9ed2bb8b6dea6ae2ddb98b38b628368e2d850dbd8b63c36b62de142b58b62ce6962d8eb9b98b63ee6a62d8b0cb18b614e6862d8ff9be8b62e16ba2d841bb68b6121ab014cd16c7ffdd45bb02d5516c2a0d945b0a534516c565de45b0b975916c2ddda45b1f774916c2b3dc45b169f5116c737d845b14ff4116c2ffdf85b155d5e16c7d75b85b1d934e16c7e4dd85b1eff5616f90b5985b0b0f4616c5b15e85b0aad5a16edf35a85ba8b14a16c30142fade42d84c4a90b61432c42de416a10b61062f82df894ae0b62a5ad82db2a9a60b6c60ee82dfe06aa0b7d54aac14e416c5f5d105b0c057816c24350de9b02dd016b40b63ffe902d84dfb80b63d7ee7ccd016c2625805b16c54016c2ab5ff9bb7cd5fe6c7b5dbf9b0c054fe6c2435df9b0be957e6c2d859f9b0b1747e6d3b1def9b5e3157f26df361062efe4ebe6c21252f9b0a71107379f3617bea7cdea5abef338f9b77c943e6f30343bedfbcd848faef37349adbcd8bfca6f363ff2ebcd8602aaf37179acbcd8bdfad733179b1e5d79e6c7a4d679b1e3d69e6c24f5279b158371e6c760d479b178361e6c5e5d079b08f77ee6c2f757b9b143d6ee6c5c3d3b9b1fd776e6f44955b9bbb0d66e6c70451b9b152d7ae6c5f14b33db5cd8f2eb57363d2695cdd566b9736172aa5cd8fcab17363c2e85cd84dbbe7363fbab9cd851eb6736281e99cdc04aba736385ea9cd8e6bb27362a5a89cd8a56bc7362f8ab1cd8e08b4737a44a91cdb78fb87363cbea1cde306b0737f41a81cdfd66bfb379d9abecd8af6b7b3629a69ecd84b2bbb36392aaecd8452826bb9d9b145d4766c2c75ed9b86cd5b66c78a5ad9b1c3b4b66c5a6dcd9b0bdb5366c2d258d9b1cf104d761b3638a289d8fd66c5e9d759b1c676d66c5a6d359b085b7566c2f6d4c19aacddd26b2b37b99a8acdde66bcb37f99ab2cdc166b4b37859a92cde7e4b8b37f81aa2cd8e08aba93859b0b6763a660b3629cec74cfe66c54458e99bccd8b73b1d33b99b0bb14e66c5ec5d99b1fb15666c5605999b17814666c28dde99b16575a66c74dda99b9cc94a66f3f25c99bca4d5266c5f15899b0bdb4266c5f6df19b1fdb5c66c5cb5b19b14ad4c66c5c35d19b169b5466c266d919b1d9b4466c59dde19b1c775866c281da19b14474866c5e9dc19b09675066c501d819b17874066c599dfe9b0bfb5fa6cb805be9b8f4d4fa6c5055de9b7ba157a6c74759e9b470741d263d363d26f74d8e4aadd3612cad74d8a69a5d362bdae74db519a9d3617aa094ce3a6c79750e9b834d7da6c2c65769b1ee76da6c20f5369b163d75a6c27dd569b155765a6f0a15169b17c579a6c7045669b172d69a6c52b5269b308771a6dd29d469b1d4f61a6e3834129d834d8f2ebf537d29abd4d8448b753629229d4d8e48bb53639cead4d8bb3b35362bce8d4d8be2bd5363822b54d8f98b55363eb6954d846db953629b6a54d8b4db15361336854d8ecdbe5362cf6b94d8ee3b653628f6994d84dd97e7bd29bc28554a6c52b5929bb64d44a6ddf5de29bac150b076c5362c2ad14d8a8aa453628e6e14d9700a85362f4ec14d8fd3a053610cefe4dd022af9362d36de4d84cda79363b36ee4d8b5dab93610f6ce4d8f13a39363cf6f64d8acda5f236c9b1e576b26ca3dd2c9b17c57326f19354c9b8685244b71936f582864d8acdbe936dcbe8914dd26c54b5b49bd20d0f6b669362c1eea4d8b8baa93610eef24ce526c5f15149b1c11650a7c937061ab24d8bdfb4936162e924de126b89362d6ea24d8bf7ae633849bb78d4126c22ddf89b1d8f5e26c2a7db89bd44d4e26c2435d89b160d5626c7d5d989b0a1f4626f3f25e89b152d5a26fe634eaa5d44dc6c6a51363eaee44dc226a9137850ac44dd2d29d54b089b152d7c26c21b5709b0bad6c26c547d309b0b1f7426d7405509b308f6426ca7bd109b16237826ce23d609b08c56826c7e0d209b096f7026c2abd409bf78d6026c7815009baf157fc6c766d7f1b17bb6fc6c71ed3f1bcf8d77c6c7f3d5f1b1c6575ba73e3638f28f8d855c9bb03ef1b089567866de361002d78d8ba4a5e37731ae78d8f58a9e363b62c78d8b1ba1e362eeefb8d8b00aee37ab1adb8dc6c6a6e3614aeeb8df0faaae37850acb8d8436a2e36175af38d8a3bace3614eed38de6c6a4e377b1ae38d8e62a8e363e6ec38d859ba0e363c0afd8de786b3fd37b1b603b6ec6eddc53b1b69df76c6ee2c55b1b43b52b5a73636178a0b36c6c6c20c5eb1bcfc95ac6c54b53519d58d8486a563748c2e58d852ba96373e2ac58d8a96a1637f61af98dfe06bba93731b0a5f6cc6e3c35331bca8d74c6c54b5531b14ad64c6e9a35131b083178c6f9495631b358768c6ffa35231ba5a570c6c83dd431b0a7f60c6c5f15031b86157ed27fa363cbabe8d8f61b7a363a32))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf1478ec7a05ee3b1dc95b8ec7d05ae3b1ca90bc665c761002e71d8bc4a9c76e76ac71d85388859b0e3b14097d8ec538c7f21bb1d85a3b6c76298e9b1d8f63bac7610ceab1d8e58b2c7615628b1d9700bcc77863ab31d85e4b4c762b52931da338ba8d3c63b64b1518ede2c5ba39c31d8f14a0c7614cafd1d8a74af47782ea1c94ee8ee20a53a3b1d9b768ec536d5a3b163b4396734763e1a8d1d8a82bd4762c22b51dc7daa5473aa3bf91d0f2e654763cbae51d8b08a94767382c51d8ecda14762b36f91d84ddae4763a0ed91d8be3beca3323b35a1748ec703d523b140f648eed874ca4d891d8400bc4762812b11dc42cb447614e2911d8f40b84763a0aa11d8b10bcca3823b1db7408ef787415adfe1d850caf8762c321e56ef0ec541554399e1d8f08bb876146e51ded70ef2ad410cdce1d8f06b28731c3bb61d7b0ec78155439b61d9ad0b5877956a163acb0ec78443a1de61d85f89e24b4c3b093b630ed949d0c3b085b7d0ec719cba7dba1d8fffb6877fe5a143ecd0ee4084b18dea1d841297b7b543b1c13590e72876165a8a1dc168bc8772f528474d90efc7b5a43b17a1490ef0fb5c43b1e1f510ec2ecd843b164f410ec2efdf83b15bf5e0efb07523d9dc1d8400a70762902d0acf60ec52d5583bf41d660ec3015183b99b579f67d0763cbab41de80eb5076152a941d8ecab9076172aa41d850bb10762d6e841dcc0ebe077336ab81df6d6b60763c22140ecc0ec517dd03b1d0d540ef56d5903be399440ec7ff5e03b1d9b580ec741c28e9d01dc9f6a4076162ee01d8400a80762e92c01dfbf6a00761502ffed8f58affb61362dfed852ba7fb7d36aefedd9ccabfb62d8acfedbc13a3fb728eac044fbf6f5fb56fdbdf5959cc75fb7e7da97ed8f06b9fb638bea7edc43cb1fb6826287ed8535befb63cd6bbed8ab5b6fb62ce69bed8eb9bafb63ee6abed85f9b2fb629168bed8bb9abc63e7db42df59cc6cfb6115ad3eddc088512327db1f0d71f6d211d47db371571cc70fb63cba83ed8f20bf7b63c32bded8e8cb77b616329ded8b73bb7b62c6eaded8ec7b37b63f1e8ded8567bd7b62b9eb5edff96b57b6176695ed8a27b97b62c22a5ed8f08b17b62aae85ed84fbbe7b7db5ab9ed8527b67b7b2b299ede4daba7b7c732a9ed8ffeb27b63b3689ed84dd82ce3e3db1e4f58f6c593da3dbaced48f6c717d7dd9e1ed8418a87b6180ac1ed85d9a07b72ddafeedfb76afbb7fe5a0bdeef76c7ff522699eedf3c0bbbb6a6feaeedaebfb3bb7d8028eedd1da904c3eddb16df5b76d6a9daddbacf50bcf65bb70ddae6edad53a9bb6101ec6edb1ef85e7b0ddbff2d7d76c70fd75db09176d76c56dd35db163f7576c507d55db1c0f6576f9f3515db1ffd7976c240d65db41316976e8c5525db1e6b7176c283545db1d736176e883505db148b7e76cfb2d79db85156e76ee594145d9ced854abb3b7fe5a1f9ed676c52d599dbf26d4676f95b5e9db0a5f5a76e16b5a9db0c054a76c2ecdc9db1e1f5276c56fd89db08014276e83b5f1db14815c76c7e5db1db75674c76d04c5d1db1ffd5476c240d91db0a6b4476d1cfde1db16735876c745da1db0af34876c2fcdc1db1e0d4a8a683b638bec0ed85dfa03b62872ff6dc16cafdb7c0cadf6d8506a7db63f6eef6d8f17abdb6a6fecf6daebfa3db78202f76d9f65addb7d802d76ddcc2a5db62e92e76d8401a9db61406c76da098a1db614d6fb6d8b35aedb63cd6db6d8ab5a6db62ce6eb6d84b9aadb63ae6cb6d8fb9a2db62b96f36d8f95acdb63e36d36d8425a4db63a96e36d8f25a8db62e56c36d8e8da0db62ee6fd6d8e5caf5b7b4cadd6d8bb2a75b639caed6dc514ab5b62a26cd6dfbd2a35b67a9af56d84e1ad5b611a2d56d85e9a55b629da1dc8f2b6c2ecd4adb0b1762b6ea5b50adbd96d42d67e5b77fca2b08dcb6eff94106dd96d8f2ea65b63b2ae96d85cab76b352db0c0564b6c2fa512dbc16d78b6c2a5562db16b768b6c5fbd22db1cdf70b6c277d42dbedad62f2705b754da816d8e2fbf9b73fcabe6d8ffeb79b68e7e9e6d8adfbb9b6177eae6da098b39b614d68e6d8f35bd9b62ad6b66d8b39b59b63ae6966d8fb9b99b617e6a66d8a45b19b62ee6866d8fdbbe9b7db5aba6d9fc4b69b62c5e9a6df032ba9b6141aec00d536c2fbd94db1c9f4536c267d38d9f26d8e3cac9b768dad26d8ff3a49b617dee26d8bf7a89b6393ec26d84cfa09b7b8dafc6dda8aaf1b6180a9c6cee36f86b42fed9c6d8b62bb1b617d2ac6dcff2b31b728b28c6da098bd1b6501215cada36c2005a8db17494a36f2eb5c8db0a815236c7ac588db09b14236c56c5f0db1ec95c36c5addb0db0b774c36c53ddd0db1d015436e46b590db0bb34436c70dde0dba5ad5836c5b15a0db9fe54836eff95c0db1ffd5036c200d80db41314036c295dff5b88295fd6c29adbf5b166b4fd6c3015df5b0be957d6c766d9f5b167347d6c25cdef5bd4755bd6c572daf5b084b4bd6c532dcf5b09cb53d6c72b58f5b08ad43d6c784df75b14d95dd6c51ddb75b0a774dd6d21d5d75b1f3755d6c71951309cbad8f2ea2eb7eb5af3ad854aaceb63b2ad3ad85caa4eb6142ee3ad8e6fa8eb613bec3ade2f2a0eb61766fdadc6d6af6b7db5addad8e6ba76b6ef4e2a9af6d6c30155b5b1e0d66d6c2fa54fc98dade0d68503beb5b15bf5ad6e46b5ab5b0bbf4ad6c2c5dcb5bc5ad0b07696b612069fe4e2d6fe6b50b5b42df70327e6b6180ab9ad85f4b66b7935a99ad8506ba6b63c1aa9ade7da824fb935b1c5f78d6626b616eacfb4f8d6f8195635b598368d6f4f954fc991ad84c4b86b6912ea1ad8ffea8ab3835bf6ad40d6c2b75fd5b0acf5f56c737dbd5b0bff4f56c704ddd5b48975756ffcb59d5b1ffd4756e8ab4387df6addc56adab62f7ed6ad8f27a5ab614bee6ad8e09a9ab6912ec6ad8ffea1ab7b55afaade556aeab6141aa314ed56c2005355b16817556ffcb5555ba2ad042772ab7c55a8aadb1efbcab6fd7eb2ad8bcfb4ab7105292ad85baa0ab3c55bacad5156d1cfd855b88294156c766df95b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x833de21ebf4f62faebd3d8602b74f617d29d3d85d9bb4f7f27aad3dc16cb34f63e7e8d3d8f06bd4f63846b53d8b75b54f63bd6953d8b39b94f63ee6a53d8539b14f63e16853d8a05ab793f27b0b155c9ecd685b27b163b4c9ec766dd27b159b549ec5f1d927bbd297814624f63d7ed13cf89ec2b1d627b52755e94744f7187a913d85d9b84f78c7aa13d858ab04f63e2a813d9ad0bf8f63876be3d8b1db78f62d369e3d8ecdbb8f62d76ae3d8acdb38f62f8e8e3ddb1ebd8f719f259dedb1ed677dac7bbd294b1ec7435cc7b8829531efb6b42c5dc63df91ea18f705b2fa3dcff2ae8f63ffada3df6d6a68f725baea3d8b17aa8f63edeca3d8b02a28f6138ac5acf91ed289d647bbc3d691eeff95247baa1d711ec755d447b2e01611ee7f95047b08677e1ec7ff59051bc3d84e2b70f617669c3dcff2bb0f79a3aac3d8ffeb30f725ba1756c61ec5fe5e87b0c055a1ee50f5a87bcd1d0f6b650f6162ae43d9ad0a90f7696af96ce21ec58659a39843d8bd0be0f62c22983cdc1eea745b07b1c711253660f7107ae83d844aaa0f63a2ac83de622a3873107b51df781ec2a6d607b159b681ec7e6d207b169b701ec766d407b085b601ec57ed007b0ac77feec58ed7fbb08676feec7f1d3fbbbd2977eefaf755fbb0a0d67eec74351fbb6b037beec56fd6fbbc4756beec7afd2fbb2e0173eeea8754fbb09c563eec2ecd0fbb9bdd7deec5b5d77bb1f6f6deee4b7570f19bddf6d687b5bd7bbf1dd55eeea77597bb370345eed4985e7bb29d159eed54fda7bb2e0149eee99a5c7bbfd9951eee687587bb1dc541eec2715fbbb95dd5eeec3015bbbb0be54eeec5f95dbbb17d756eec5d5d9bbb15d746eec275debbb4d875aeecd55dabbb286720986577773bae5dd8beba97763afec5dd8e3fa17763e7ef9dd85f4b387373bb0bb36ceed361d33bbb6d974eee4b74395da9dd8f49b27763cda89dd84b6ab6d3e3bb149548106c7771dbad1dd854da47763d36e1dde1b2a87762d36c1dd84cda07762e2afedd8aa3afb76158ededd8463a7b7614baeedd8b2eabb76113acedddb6e870731dbb60217b6ecc8c5aa39b6dd8f2eb5b76153696dd8fcdb9b762d36a6dd842db1b76120e86dd8fe3918fbf5bb14455d6ed5c9c1089dadd8b08a6b763e1aeadd8a82aab775b6acadd8563a2b763d8ef2dd8b4dacb763b36d2dd854db547325bbca5d716ec54b545bb0903616ed04c505bb08037e6ec22b579bb1cad6e6ec244d39bb1e13766ec29ad59bb166b666ec79ad19bb096b7a6ec55ad69bb16736a6ec25cd29bb1d73726ec2dcd49bb1f73626ec2fcd09bb090b7c6ec572d71bb1f1b6c6ec77cd31bb084b746ec532d51bb148b646ec746d11bb1f4b786ec5dcd61bb32a9686efc57521bb1e05706efd57541bbf35d606ec7fc501bb23177faee2d757ebbf0d96faec76fd3ebbd75d77aec50dd5ebb1cd767aec2b5d1ebb16d77baec74356ebb9ab567da75d762c32975d8bdfb9d770ebaa75dce76b1d77336ac5e4c3aef3475f6bb0a2f5daec5f7db6bb15af4daec777dd6bb1dc555aec5c3596bbdb2d669462d7616ca3f56f9aefa57566bbf0d969aec741526bb487571aec536546bb142161aef7d6506bb1dbf7eaec7b5d7abb16196eaec5efd3abbb49d76aec58455abb0be166aec7e7d1abb58270fef7d5762e92b55d9fc4b557752ba955dbc13b9577d2baa55d840ab15763b4a855d8ee4be5763a0ab95d8594b657690ea995ddbf2828c3d2bb0b6520706a5761002c95d8ff8a257617e2c878f8aec569562bb174968aec7ffd22bb413170aec280d42bb08ad60aec784d02bb0a6b7f2ec59ad7cbb1e6b6f2ec25ad3cbb1673772ec25cd5cbb1d73672ec2dcd1cbb15cb7b2ec532d6cbb1c6b6b2ec726d2cbb148b732ec746d4cbb1f4b632ec20550cbb1d057d2ecfe4574bb0bf16d2ec772534bb1725752ec594d54bb3d4d23307297610028a5d8ba4bc977c73ab25d8b74b4976162a925d8f8ab89762c32a25d9ad0b09762c76825d8ecdbf1762b36bc5dc7ceb71762b4a9c5da098bb1761406ac5dd44eb317614d68c5d8b35bd1763cd6b45d84b5b51762ad6945d8b39b917612e6a45d8eb9b117616e6845d8fb9be1763816b85d8485b61762b96985d8f55ba17617d6a85d8a0db21762996885d8a45bc1763a36b05d8fa5b41762d56905d8bb9b8176102aa05d8e82b0176151a805dff8ebfe77413abf9d8b92b7e763b929f9d85f8bbe761092af9d8bc4b3e7616821d70c7cef2e75ef3b41315bcec29adaf3b166b4bcec79adcf3b156b53cec59cd8f3b097343cec75cdf73b1f735dcec2fcdb73b090b4dcec77cdd73b148b55cec5dcd4739cb9d8feba2e76286ef39d8eabace7615aed39d8e6ba4e76a3bef028f1cec7815bb39a39db4c3b0e767f12839d8ff8bf67617e2bd9debf4bfba3bb3b08014ecec5d25db3b413156cec280d9b3b0a6b46cec59adeb3b1e6b5acec25adab3b156b4acec59cdcb3b097352cec75cd8b3b0b7342cec7dcdf33b090b5ccec5a2db33b15cb4ccec7aadd33b0beb54cec506d933b1f1b44cec532de33b148b58cec746da33b1f4b48cec5aadc33b177350ceccaa5833b9a9d40cec7fc5fd3b14095f4ec2fc5bd3b1e814f4ec2a35dd3b1dc9574ec51c59d3ba9d1474ec7d05ed3ba69d5b4ec2055ad3b17254b4ec72a5cd3b178d504e69a7616cac69d85d2a1a76170afa9da4b0aea762ca6da9d8b6985c4b353b0801754ec5d25553b6987654ec2125153b1789794ec5e85653b0b41694ec7a05253b1621714ecf99d453b0b65614ec7695053b1dc97e4ec71c5793b1d056e4ed21d5393b14e3764ec284d593bf0d9664ef7d65193b1dbf7a4ec5efd693b949d6a4eefcb439ad949dc24eb9276f4c2a49d849fb1276d1fe0bdec24ed84c5f13b1fdf5c4eed8043a7dd89d8f86a62762c22e89ded96b8c73513b4131644ec59ad113b096b784ec25cd613b0b73684ec532d213b1f4b704ec74150e39a09d8b29b02761346809d8bb185c4bfe3b08015f8ec5d25be3b932d4f8ee5c75de3b0a21578ec56259e3b) (ReplayFast.packedGroup 6 0xce03f032a380e2f8af603cd9eb88d36c071e936b01c72dd2c0717c97301c7f254c0709536301c554d0c0708d77d01c20bd7407b7fd6d01c586534071d9b7501ec775540714db6501ef4a5140758ff30107c80e16eab203f101b480e282e92038e5bb3ed3c4079c035101c586584070b674101c535df80709575e01c5d9db8071657461e6700fc806ec03c4d6ab00e3a6ecc038b2ba300ea5eaf4038a6dad00e3b36d403b7eda500e3b8a1736f201c2245480714916201c7245080715e77c01c5d9d700752f56c01c7d6d300708db7401c536d5007169b6401c266d10071d9b7801c59ed60071dc76801c51ed200709bb56647800e2e2ea003858bb000e4fba8003843bbfff7e7fabffdfa5eb7ff62c9ef7fccffec7975dffb1e9357fec7b0d9ffb0ab347fec57f41585f7fd8e2fb5ff36ffb159b49fe75ff6100297fd8ba4b9ff730faa7fd8f58b1ff6136287fda25fbeff7543abbfd8462b6ff79a3a9bfdc2bebaff7c46aabfd8be2b2ff617d28bfdc3c2b51d3e7fb14b759fec563da7fb1fef44be64ff63a0ee3fd8be3bc5f347fb16c56dda70ff6141a83fd843bbf7f63ffebdfddabeb77f743fa9dfd8bfcbb7f63ff2adfd8602b37f613ca8dfdeb7ebd7f7a3fab5fdfcfe826fbabfb1ed920b3657f6154ae5fd8e28a97f6c43e458ee2fec7e6d0bfbf87561b27e7f63e1ab9fd8bb3b67f612ae99fd8a6bba7f616cea9fd852bb27f611ae89fd8bebbc7f783fab1fde89e8795ba3fb1fff48fec227dc3fb1f0d0fab687f63c3e81fce0fec286525f981fdd37ebfbf7edfa27dcdf7ec58edbdfb1e3b4f7ec766dddfb179b577ec5f1d9dfb7821477eef4a4fd0df6fd8f86adbf62ece857ceb7ec7ffd2dfb15ff737ec7c34106da6fd8fffb1bf7a5fa86fd8f6ebebf613babafd8fcbb6bf628ae9afd8a7bbabf63b3eaafd8affb2bf7e5fa8afddc3e87c3be5fb0a19597ec781525f9d2fd8b27b8bf325fb17c5417e78bf62e2ea2fd858bb0bf638be84fcc17efc7b5f9fb2e015e7ec5e9db9fb1fa74e7ec219dd9fb1c67567ec5a6d99fb099b467ec766de9fb085b5a7ec2f6da9fb16bb4a7ec72edc9fb159b527ec5f1d89fb093b7c02613f63ffef8fdedbeae3f616eed8fd8b4fa63f63dfee8fdf996aa3f63a1ac8fd85d9a23f63e7ef0fdda5eac3f63c0ad0fd8587a43f61432e0fd8be2a83f7e3dac0fd9700a03f7350aff7dc51aafdf62f4edf7d8fd3a7df610ceef7d8e33abdf6ea96cf7d8b4da3df61336f77d8ecdaddf610b6d77de142a5df617b6e77d8b5da9df63976c77d8acda1df62f8efb7d849daedf63ffab804edbec7ffd36fbf57d75bec52dd56fb157765bec743516fb0bb379bec781566fbed7d69bec70dd26fb0be971bede58546fbbd7d61becd68506fb163b7ebeeda143c75bd7dcff2b75f63ffa9d7dd59eab9b3dafb0a1956bec5f159afbf1ed46bef11f5ee11f57dc4be89f736afb17176abec247d2afb27dd72bec71cd4afb1fc562bec781552f9857d84abbe5f629aeb97d85b3b65f614ae997d841bba5f62fae897cd4beea87592fba61d1ad0625f63d7ec17cf8beef4a562fbd51d68bec25d522fb1d1570befa46542fb15d53ee3705f6123e817d85d9bf9f730fabe7d8506b79f617be9e7dee3ebb9f6118aae7dc93eb39f62d8a8e7d8e62bd9f63c0ab67df33eb59f617ee967def1ab1f33ccfb0a19533eec8758cfb2e01433ec5e9df4fb08675d3ec719db4fb169b4d3ec766dd4fb085b553ec2f6d94fb159b453ec24ede4fb7147593ed44fda4fb5bdd0e57649f638e6e27de13ea89f61432f61ce13ef21f504fb1fc57e3efd87578fb1f154c8e771f758fa9c7d850cbb1f768fa160ed63ee51f598fbb47d463ec583de8fb17c57b0e6d1f61312d47ddcdea6cf328fb1715723ec225548fb2e01623ec5e9d08fb08677c3ee64d428cdb87d84c4b21f3b0fb1ffd496e661f710fae87d84c4aa1f617bec87ddcdeb6cf310fb907d783ec2c5560fb0a19683ee62f4381d907de3deb81f7517aa07d8eefb01f6381e807daa9fbfef6b5febfbd8ecdb7ef613769fbd8be3bbef6f582afbd8e09b3ef7cf9a8fbd8be2bdef71b7ab7bdd3deb5ef6112a97bd9700b9ef7a052deecd3dec7815c3d9c7bd8a1ca1ef63826fbbdd2deaeef7cf9adbbd8e07a6ef62f8aebbd8ffeaaef68262cbbd8535a2ef63cd6f3bd8ab5acef62ce6d3bd8eb9a4ef63ee6e3bd85f9a8ef62916c3bd8bb9a0ef71b7afdbd8f06af6f67d96ddbdad6fa76f62f42edbdcbb6ab6f63c0acdbdd59e828bb1b7b0ad77adef04756b7b1c116adec54152b7b83b572deca06d7c41a5bdf11ab16f7717af398c2dec735df37b161950546e6f7917ad9bdd95ea66f7757ae9bdc0deaa6f6123ec9bdf8dea26f63e2a8534f8def46f5637b1e0542d6746f6a3be91bd8acdb86f63b36a1bd8433b06f65c02f61cc0dec2315fd7b1d155f5ec2c55bd7b091f4f5ef3475dd7b17d7575eef0f59d7b17a1475ed477ded7b15395b5ec2a6dad7b159b4b5ec5a6dcd7b1d9b535ec57ed8d7b0ac7435ec219df57b42df75ee6eaf63d26dabd8f36a6af612daeabd8eebaaaf62c32cabd8f86a2af7b5baf2bdf89e82173657b0be9695ef72f5257b14ff715ef0af5457b1e0d4f7670af6167e82bd8e86bf2f79f6abcbdc6daaa773b97b0bb34e5ec247dd97b94bd565eed2f5997b1f3f465ec7435f369f4bd858aa62f3697b1e0d6a5eed4f4764d94bdf6d6b92f73ddaa4bd8506b12f7f17a84bd858aaa2f3f17b98bd545e6e2f65c02d8bdd70e9e2fb317b1f15745ef4e65e3b9a8bddb00824fb917b1453445ec767de17b0aff585ec7575a17b1593485efbb65c17b1e05505eee5b5817b0be9405ec2ecdfe7bf9355f9ecd685be7baa1d4f9eed805de7b2e01579ec52fd9e7b0867479ec519dee7b1e0d5b9ec5b15ae7b83754b9ec766dce7b179b539ec7ff58e7b159b439ec5f1df67b51df5d9ef9f94f041db3d8b62a6cf614beeb3d85dfa2cf3567baa1d659edb97d10518b3d848fbccf7087ab33dc49eb4cf62d06933d8f41b8cf629fea33d8b97b0cf62c0a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac23da4ab308e3b368c238b1dbd08f2052b42385ebb508e2d8a9423d661b908fb76aa423a098b108fe88a84238535be08e2ad6b8238b39b608e3ee6982385f9ba08e1216a8238bb9a41d39047142f4411c257de047aac30eb76c08f692ad023cbbaa408e3b36e0238a6da808e2c76bb1ce011c7d6d0047b13d39d87ff0e2c1ebfc38e36b7f0e14be9fc3e0e1bbf0f1906afc38eafbab0b9f87161147e1ea6d5ef87ef215be1e330daf87bec34be1e870dcf87c7c353e1e1f0d7985c7c38f088203b0f870a5f7de1f330d7787897d6de1f0b0d37871c6d75e1c21d55787c23565e1ed87517870bb379e1c795d678751df69e1c781527870a9b71e1c566d4787169b61e1c766d078716bb7ee1c57ed7b8708676ee1cb8053b87f5c376e1e52d55b87d5c366e1d04c51b872a491f657d70e118ab5c38e62b7b0bab8788b54ae1d04c5cb87166b52e1c25ad8b87097342e1c2dcdf38714cb5ce1c7d2db3871d054ce1c77ddd3871dc554e1c5a65938708a544e1f7b0de3870b3958e1c7255a38714e348e1c5165c38709a504226870e3c22170ee0e1c58a503871ce77f61c71b51905bec38f088223bbd87c2c34f61ed875dd87897d5761c71b59d870bf74761c77dded879e1d5b61c7815ad870a9b4b61c566dcd87169b5361c766d8d87087b4361c57edf587163b5d61c5eedb58708674d61cb805bae9eac38b7fb0b0b5587dfe56561c76ad15870bab7961c25cd65871f736961c5d2d25871ccb704e78b0e112aa2c3eec18b80385871fff4161c25ddf9878a83047f6f30e3ffe961cee61c784519059cc38f8abb30f7dfa35a0d661c5b156985ccc3852fb2a0b19871e11051b7d30e14be897cda61c704da9870bb34a61ffcb5c98799695261e55c5898727dd4261efbb5f1871e5d5c61c7a4db187c9434c61c54f5d18717235461c7c8d918708a34461c528de18717535861e3d0da187edad4861cfe25c1870be95061f0ed5818794b54061c72fdfe87cf595fa1fdb65be87c8314fa1c79fdde871def57a1f10c59e8794c5219f63d0e286ef7438b08add0e2c32d7438f86a5d0e2a0ae743c641a9d0e2b5ac7438bd6a1d0e3efefb438f3faed0fb0eadb43d75aa6d0ee3b6eb43e6b8aad0ffd6acb438a0da2d0e3836f3438b39acd0e12e6d3438b25a4d0e1696e3438535a8d0e1236c3438bc5a0d0f123afd438ef7af50e138add43eaa1a750e295eed43e218ab50e15f6cd438b7da350e1336f5438ecdad50e3d36ac82eaa1c79bd2a87a54372a1d829c11b5a5438e58b150e16a28543d7c1be50e75c2b943f7c1b650e104699438b29ba50e3886a943a97a872fb92870a5f44a1f05f5e28715ad58a1c5eb5a287aa4348a1e52d5c28715d750a1c235d828709d740a1f61d5fc87aeb55f21f35c5bc87feb54f21c506ddc8716735721c2d2d9c87891d4721c5d5dec8709c55b21c7815ac87b4954b21c820dcc87b4955321c766d8c87163b4321c5eedf4871c7b5d21c2fedb48708674d21cb805d487dd7505ab6a90e3d26ca438418a290e2a0af2438b08ac90e2c32d2438f86a490f7706e2438492a890e2a4ac2438e92a090e3f92fc438aa9af10e2e3edc438e8fa710fb0eaec43d75aab10ee3b6cc43e6b8a310ffd6af4438a0dad10e3836d4438b39a510e12e6e4438b25a910e1696c4438535a110e1236f8438bc5ae10f123ad8438ab7a610e138ae843da4aaa10e3b36c8438a6da210e12f6f0438f93ac10e3962d04385a8a410fcf06e0438417a810f5f06c0439d70a010e1046ff83f7c1afe0e2ca6df838e21a7e0ea5ea161ef7c1c264c8ba1af8384aeb3e0fef068f838e5c8ac63ef0708015bc1c594daf0708434bc1fbec4a48de7838b6ca9e0e3df2c7838f68a1e0fc88afb8397bd8b3eb77070bb36dc1c5b153707996975c1e55c557070abf65c1ebad5170732a979c1ffad5670717a169c1c54152707838371c1c5c5547072e0161c1f760c175d8383e6c1bf60e3b8abd83c341ada0bbb0708674ec1e7bf428cded83da4aab60e47a29e82e6c1c7ebd1b0717497ac1f35c56b07141b6ac1c59cd2b07098b72c1c2d2d4b07891d62c1d99850b071caf7cc1ed25573071d9b6cc1c536d3307163b74c1c2fed53070b4764c1c7b1d13071cb178c1c2ac56307c31d68c1c2d4523071da970c1c56a54307092960c1f6a0d03071c957f41c77257d070a1d6f41c26952fc99e83da4abba0e3b36ae838a6db3a0e17f68e8385a3bda0e298e9974db41c2295ad0716994b41de085cd071d9b5341e720d8d073e771deb61a0fc82afa83de94b62737507ff2d056b76a0e2c769a838f63baa0e6b421c5cd541c58451905ca838a36a25f31507150f7941c71b512f9b2838b08850dba5071fff4941c27fdc5071dff5141c23fd8507f4830a1f60a0e3ffefc838a4faf20e3d3edc8385cfbcff3390714db7641c58eca4e1ac838a6db320e2c766a40c641c5efde907c3fd5a41c787da9071fff4a41e020dc9071edd5241c277589071f974241c515df10714f75c41c2bddb1071d9f4c41c57fdd10790835441edff591071d9b4441c219de1072e015841f2bf5a107ea1d457e6420e2ff2e0838602a820f287ac083fb94820db010715bf7f81c2ecd7e071fff6f81c78153e07e0037781c7fe55e070c056781c27951e079b037b81c265d6e071d776b81c527d2e070bd77381c2cbd4e07b7fd6381c766d0e0714db7d81c58ed760790296d81f7f24e1059b03f901bac0fd206ab038448b2c0e29228b038e48bcc0e1452b3038af3b4c0e2ece93038458b8c0f5f0aa3038b0cb0c0e3eb68303846dbf40e29b6bd038e6db740e2d369d0384cdbb40e3b36ad038bcdb340e2cf68d038ee3bd40e164eb5038a3db540e3a0e9503b7edb940e138ea503de94b140e3cea850384babe40e382ab9038f0ab640f62069903cffe82973d207b6035481fc40d920716194481c595d2879f103843ba040b62071e5d6881c7be5220716397081c2765420717b96081c7ef416798103ef01bf80f3c06be03fb948255bbc07f7290a6b6780fee52ee0385b3ab80e14ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16114009c7c35ffc722c15ff1e9ed5bfc71d9b4ff1c566ddfc78fe357f1c7cbd9fc71ff952b163f8e2bf2f7e38f68adf8e441e0940ebf1c52d5743997e3ff96b9f8f5506a7e38f1fac2a38fc7ad6343f1c5fe5f7c71ff95df1c3015b7c71e4f4df1c7975d7c71e9355f1c7ffd97c790e345f1c78f5e7c70a8359f1c560da7c71d8349f1c5e0dc7c71f5351f1c234d87c7179741f1c23ddfbc70bdd5ef1c50f5bbc709ff4ef1c7f5ddbc71f2f56f1de63d9bc7161946f1c766debc7159b5af1c26edabc70a274af1f0455cbc73e9152f1c7ff58bc7eee342f1c28fdf3c71f0d5cf1d92c5b3c760214cf1c7d6dd3c708db54f1c5a6d93c7099b44f1c70ede3c7167b58f1c51eda3c781e348f1c5855c3c7151550f1c7be583c71e390bdc6078fd5c6fee3be58afb8e2bf2dee38552a7b8e718228b0f771c7b0d5dc714b56771f88a51dc71c837b71c7cb56dc71c736b71c2dfd2dc7eae37371f938d4dc7dce36371c5a6d0dc764b17d71c297575c77cb16d71c70ed35c70b1d20ef7ab8e282aaae38f32b2b8f40528ae3d471bcb8e2d36b2e38fadb4b8e10f692e3cafeb8b8e2f72a2e38f14b0b8e3c7282e3851dbf38ee292bce384cd879ebb9c7e4e34e71c5a6dd9c71c3b5671c59ed99c715f94671c7be5e9c71d315a71c2745a9c71e394a71d077dbe59e4e38fada938e10f6c4e38afda138e392af8e3cc71ae38e3f72d8e3eafe874e331c71e997471c26e48b1da8e38e1db238e2cf688e38f14bc38ee292b0e38e28b438e3c72df2cc871c7ffdc1c7ef635071c5a5d81c709774071c2d7dfec708ff5fb1c5bfdbec7babd4fb1ffcb4107def638fffabd8fcec6cf638fafa3d8e17aef763ff96add8e3ffed763e941a5d8e2c22143ef3b1eed8d4ec7164163b1c595d0ec7ff2d7db1eaa0c3b6dbb638b8bb6d8e3cba9b63e9b1bad8e3b2aab6385cab2d8e103e8b638aefbcd8f0b7ab3638a5aa73b3a6c7ff2d49b1f0d8dc6c71c1f51b1c704dfac5c363c641a0d8f6506db3cfeb1c78fd7ac70a2f6eb1c2b5d3ac7161976b1e9cb56439ad638f27a358b9ac70bbf46b1c56fdeac717175ab1c593daac71fb74ab1c2c5dcac70bb368b16958f0ac6c5638b27ac58b0ac708017cb1c7ffd72c71f016cb1c285d32c71e9774b1c765d52c7ff2d64b1fb98d12c7dc1d78b1ff98c29cdb1638fdbb458e38be9163ff96b858e3b7ea16385efb058e10ee8163f731b798bfcc71c6d5f31c28451905de63e7e1a798fff8627dcf731c26255cc716c56731c7afd1cc715bf7b31c593d6cc727dd6b31c50e52cc70b177331c5efd4cc7f4c36331c54b50cc78f237d31c79ad74c71d736d31c522d34c732a97531f718d54c7e4636531c525514c70b157931c7c5564c716196931c5e7524c7159d7131c5a7544c708d76131eea0d04c71cd77e31f6a0d78c7cab569917718e2a5a9c63d661bb18f1e46ac63eddab318e14d68c638ab5bd18ef4c2b4638b39b518e3ee69463cc11984c3c8c7bda35231c297d88c7c17d4231c54b5f0c7acc35c31e3c8db0c71ffd4c31f61f5d0c70a6b5431c79ad90c7156b4431c59cde0c71d735831c7dcda0c7090b4831c522dc0c717735031ccaa580c775614031c7815ff479fa35fd1c2d5dbf47fda30ad767e8e3b8aefa3f3d1abe8f7506cfa38bd6a3e8e2b5af7a3f151ade8e13aed7a38aeba5e8e2f42b83cf3d1ff68d4f47176f63d1e2e8d0f4717a17dd1eae8d77471d9b6dd1c566d374709bb75d1c5f1db309aba38433b2e8e5c02b4f4c5d1c2005e747a9d159d1c2125a747b3ed49d1c7f7dc7477a6151d1c71c587470a7141d1c9decc70dfda38b08b8a8b7b471e936ed1c78953b47092576d1c54955b47081f66d1c707d1b4782837ad1c235d6b4717ad6ad1c56b52b47152d72d1c58454b47150562d1c7c350b471d1f7cd1c5c7d7347acc36cd1e3c8d33471ffd74d1c200d53470a6b64d1c59ad13471e6b78d1c25ad6347167368d1c25cd23471d7370d1c2dcd4347141b60d1c212d034714cb7f51c272d7d471d1b6f51c7d2d3d471d057751c5abd5d471dc56751f1a8d1d47156f7b51ea2756d4714e36b51feb752d479a357351f98754d47e7a50b2971a8f692a86a3cde4bea8e3b36baa38a6db6a8e15629aa3be68baa8e2d76aaa38f5db2a8e2d368aa384cdbca8e39f6b2a39af5b4a8e2bb292a3c16485513c547e0a35151c717d8547acc34151e3c8df9470a6b5e51c79adb947156b4e51c59cdd9471d735651c7dcd99470bf34651c242de947148b5a51c5dcda94732a94a51e428dc94715ad5251f61f58947f0a34251c5d5df147b4955c51c2d5db1471d9b4c51efbf5d147e2c35451c5eed91471c7b4451c2fedbae9f0a3f6d6ac28fb76ad0a3c83aa127321471fff4e117828f5e46a0a38f57b028f598680a38ffebfc8e4fbabf238ad6b7c8e3e1a9f23ec3ebbc8f60461caed791efbf59e47dd837b9163c8e8262acc2fb91c20056e471fff6b91f6c8d2e471e957391c56554e47175f6391c56b50e471f0d7d91ecc8d76478683641176c8f59869b238ffebac8e4fbaab238ad6b2c8fb13a8b23f161bcc8e3e1ab682d991f8b0ddb05d3238f49a4c8e3ffee3238b74a8c8fca46c32385a9a0c8e10aefd238e7baf48e2b3edd238f6fa748e3bfeed238447ab48f1906cd238b0ca348e2f5af5238a96ad48e286ed5238f3fa548f47faacc2f291c7ffd4a4781236291c2a5d0a471e777c91c7c7d72471d5f6c91c23fd3247150f7491e25f5524716196491c51b5124717ad7891c56b562470bb36891c5b1522471dd77091c21fd4247097f6091f6ed5136981238fffbf88f1906be238a96b788f0c469e238a12bb88e102eae238a5bb388e3fde8e238a4fbd88e3feeb6238b0cb588e2f5a96238b62b988f5986a623846bb188fb76a1d1ec311c7ffdf4479a235d11c55ddb4479cc3059b6688e3ffeea23c511aa88e113eca23ce6182abb14471fff7911f0df564471e976911c5d7d24471d0f7111fb08d444716ef6111c53150447146f7e11c7ffd7847befd6e11e40a53847942305eb7b08e3ffe) (ReplayFast.packedGroup 5 0x67c6fdc9c5d257727cd716dc9d5f053727141b75c9c59cd57270b4b65c9c232d17271d0579c9c2d5d6727f78569c9f75d52727092971c9c5d5d47271dc961c9c538dcc3983938b0cbf64e3e1abd938b08b764e3cba9d938f49bb64fab26ad938b91b364e29468d938a57bd64fbf92b593f968ab20bab2766614ac9f164dcb270bcf52c9f8b0d6d05c593b4b3a164ec962f993bc58ae64fc82ad9939700a664f7a52dd1cf4c9c79755327de9364c9f7f2513271e9978c9c26656327ac8368c9f3f452327094170c9c2cf543271d9b60c9c74d503271c077f49c741d7d271fd5053a77a4e3cba9e93efe4bba4f5906ae938ecdb3a4e13768e938f03bda4e3a0eb6938b9cb5a4e13b296938f6cb9a4e167aa69384a0b1a4e2baa4330c349c71b57dd9fa93f689aea4e3b7eda938fffa6a4f4526ea938b4baaa4e12eeca938ba7a2a4e3abef29385afaca4e11fed2938b7fa4a4f9ac6e2938602b7d8b45271e4f6149c21dd05271fff7e49f124d79271eff6e49c57fd3927175f7649c7d7d5927a4936649c743d1927bc137a49c2f5d6927d7e36a49c7ffd2927d2837249c2844287da49384c4af84b8927d0934249f624df12714d75c49c30159ac5d893e6b1a624e180ae893841baa24e39aec893d849a224ffe5af093ee6182b5b6127e5130f2b7424e106290938b0cb824fde26a0938e20b024e2c2e80938a2bbfc4f3e26bf13ff96b7c4ffcc61516cf89f944c39cdef138f2eabc4e2a0acf13f5b1a3c4ffc26f713e389adc4e3fded7138f6fa5c4f9ac6e7138ffca9c4f8226142ee389fec4d0e27ff2d0e0f7ec4ffa26bb138462b6c4e2e2a9b138e0abac4e3c2aab138be2b2c4e3f8a8b13e189bcc4f9ac6b3138ffcb4c4fba269313fd09b8c4e381ea3138f01a0d3386271e234189fe84c111dfd13e6b1af44e3ff29d12ee89ffcb42c7d9d13ff96a8d8bda2716e75689c285d9a270a974689c765dea27cd635a89c3015aa270b674a89ff84db839e5138fffa944f7c26c513854aa144e2c2ef9138f5bae44e3f1ed9138ff7a644e3abee9138bafaa44e29bec9138f6fa244f1ac6f1138bfcac44e3ff2d1138602a444e285ee1138a6ba844e2c32c113b330a044f4e5aaa1cff09c52d55505be13e3f1b784e118a9e138e8abb84e162aae138b8ab384e382a8e138f0abd84e3c9eb613fd09b584e2c8296138e14b984e3eeea613847bb184f0ec68613de098595bf42717175d09f704db427aa134d09c2a0dd427bc130feb6a84f8426ca13d909a284e17fef213de09850db64278d636909c301524271cd77109eea0d4427ff2d4e097084e3ffe82138f7fbf04e17aebc138602bd58bb827083156096704f9ac6ec138ffcbacf358271fff6609f504d18270b5f7a09c23fd68271cff5fb17504e3cba94138fffb904fb026a4138ecab104e172a8413840fbe04e3ebeb813856fa2d8bb027f7634c09c247dd0271e5d5409c7a4d902797e34409c2a0de02715835809c760da02717834809c2ecdc027ff2d5009c28fd8027))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16bb75a9c7aed56a709bb65a9c5a6d16a7099b79a9c766d66a7157b69a9c7ded26a714db71a9dad0546a7170561a9c979c150983538fffbf54e3b7ebd53d4a9b754e3c469d538491bb54e2a46ad538591b354e3b3e8d53846ebd54e2bfeb553e6b1b554e2ff295538ffcb954e100aa5538602b154e2fca85538fb2be54e13cab9538457b654e106e99538b0cba54f42521712d4a9c9f7592a71c5f44a9eb94de2a7085758a9f358da2a717f948a9c7fe5c2a70c0550a9c279d82a70b6740a9c5865fca7ff2d5f29c245dbca73bdd4f29c5845dca7596175296b94f94a6ce5385cfa394f9ac6f6538bfcad94e3ff2d6538602a594e105ee653846ba994e2c32c653ff96a194e383efa53ea30ae94e3e1ada53f529a694e3b8a16aef529f008d54a7c5fd30107294f0d268a53ff96bc94f9ac6b2538bfcb494e3ff292538402b894e180aa25385f2b094e2fca82538fb2bf14e13cabc5385efb714e2f5a9c538ad6bb14f88a6ac53ff0eb314e111e8c538afbbd14e3caeb4538f86b514e2c229453b4b3b914fc82aa453de94ba64b88a783934229c755df0a715d75c29c275db0a714374c29c5f5dd0a79ad95429f414d90a717a14429ee0f5e0a750475829d04c5bc61d053fc9ea414f5f0ae053f49ea814e3b36c0538b1da014e2f76ff938e3dafe4e17f6df93fdc9a7e4e1406ef93a098abe4e2cd6cf9384b5a3e4e12e6f79385b9ade4e16aed7938a65a5e4e3e96e793eebaa9e4e3a0ac7938baba1e4e2812) (ReplayFast.packedGroup 3 0xb5f5569c23fd95a71cff4569c5bfde5a7cd635969c5fe5a5a71ff94969c3015c5a71d2f5169c775d85a716194169c21bdf9a71dc55e69e7d8db9a71f0d4e69c5845d4a5ecd38f2eab34e3ffeccd3c1a9a334e152af4d38ecaad34e172ad4d3850ba534e103ee4d38fafa934e39bec4d3856fa134e13bef8d38aefae34e1702d8d38420a634e3fbae8d3851eaa34f9ac6c8d38bfca234e3ff2f0d38602ac34e2fcad0d38fb2a434e13cae0d38e17a834e39aec0d38b0ca034f39daff538a36afd4e38dadf538ad6a7d4e3e1aef538b08abd4e281ecf538aafa3d4e135ef7538ee2add4e114ad7538b4ca5d4e6af6e75385b7a9d4e29c6c753cda9a1d4e3a72fb538a5caed4e28b2db538ffe8935b36a7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9d384e4b274e11ce89d38b1bbc74e296eb1d38b5bb474e3cee91d38abbb874e2eeea1d38e7bb074f9ac681d38bfcbfb4e3ff2bed38602b7b4e2a6e9ed3852bbbb4ffe5aaed38b0cb3b4e2b6e8ed3d541bdb4e3e1ab6d38bd6b5b4e2b5ad452cb69c787dcda7fa935369c54b58da71e4f4369c5c5df5a708775d69c7ffdb5a7ecd34d69c757dd5a7) (ReplayFast.packedGroup 0 0x3174e2c9e85d38400be74e2e92b9d38fffb674f2da699d38540ba74e2d62)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 52, 65, 78, 90, 99, 113, 121, 123, 131, 155, 169, 173, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h52, h65, h78, h90, h99, h113, h121, h123, h131, h155, h169, h173, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b45 b49 b56 b60 b61 b65 b77 b84 b86 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 113261241024556)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 22 ||| pos 39 ||| pos 86 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| pos 39 ||| pos 86 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| pos 39 ||| pos 86 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = false) (b86 : f 86 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 78, 172, 206] := by
    by_contra hno
    have : (pos 22 ||| pos 39 ||| pos 86 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 78 ||| 2 ^ 172 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h78, h172, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b39 b86 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 122)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 60 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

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
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 130)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 65 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 65) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 0 1 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 65)) (b65 : f 65 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [130] := by
    by_contra hno
    have : (pos 65).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 130).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 130/2=65 by decide, show 130%2=0 by decide] at ek; simp [b65] at ek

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
  have b65 : CertH5.Sinz.extAssign p w 65 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, false, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b65


namespace Packed33Bank.L4Data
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
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
