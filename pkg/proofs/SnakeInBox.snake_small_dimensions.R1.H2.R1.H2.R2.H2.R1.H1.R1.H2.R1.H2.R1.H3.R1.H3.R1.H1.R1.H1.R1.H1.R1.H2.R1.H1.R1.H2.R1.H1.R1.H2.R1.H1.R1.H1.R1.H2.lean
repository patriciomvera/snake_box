import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(3,false,false),(55,true,true),(7,false,true),(11,false,false),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(3,false,false),(55,true,true),(7,false,true),(11,false,false),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 21441080778755))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 25840603750407)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 31337759301653) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 2080595987) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 55528894275589))) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044227608610) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103))) (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 103915460059277))) (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288703145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 17248559293))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 55531042021381) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 57729796874249))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 121509793849485) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65427317907539)) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804116066455) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 136904298930391) (leaf 136903762043081)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136904298930377) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867093) (.fork (leaf 68727329300565) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310192311) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523833403) (leaf 8255332411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4227433))) (.fork (leaf 4243821) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4489613) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4407719) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4440533) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 97) (leaf 738238467))) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 13087563907) (leaf 7147429601283))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 108311358775427) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 39035280089091)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 22541129293831) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40134925950981) (leaf 40134926016521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 43433863553039)) (.fork (leaf 43433863667727) (.fork (leaf 44531361898509) (leaf 44531361898505)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 120900256527653245146988680))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 18143619768329))) (.fork (leaf 18143619751945) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (.fork (leaf 14698373275) (leaf 51129505521691))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 121506572230805) (leaf 18144022454295))) (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)) (.fork (leaf 130303739125925) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 129968307114531869905174670) (leaf 92487031319406406267060242))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 103915996995749) (.fork (leaf 65425170161715) (leaf 65425170161687)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 135801968320663) (leaf 35737953558581))) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 69823350956087) (leaf 96114251522628260181950494))) (.fork (leaf 4362575921) (.fork (leaf 12953575585) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 117111478853765) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 118211393151111) (.fork (leaf 40136939708425) (leaf 44535120453641))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 59928551710789) (leaf 51132727140421)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 121509793849541) (leaf 121509793800333))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364644900102929465358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609439695047)) (.fork (leaf 122609439662223) (.fork (leaf 62127843434573) (leaf 62127843434513)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912724066449) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 65426781003847) (leaf 65426781003799)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 142662397276985583665217688) (leaf 123709890928797))) (.fork (leaf 69825364418639) (.fork (leaf 105785658228184424664186910) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 15504007331) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407143526599)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 147498100659037338362216648) (leaf 139104127590573))) (.fork (leaf 140203773452463) (.fork (leaf 67627683438643) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8255332459))) (.fork (leaf 16980598971) (.fork (leaf 16846119099) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4292879) (.fork (leaf 4243733) (leaf 4210967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4342041)) (.fork (leaf 4325659) (.fork (leaf 4243741) (leaf 4342047)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4309291) (.fork (leaf 4243763) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (.fork (leaf 4358455) (leaf 4260159))) (.fork (leaf 4260161) (.fork (leaf 4243781) (leaf 4276551)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4342097) (.fork (leaf 4342101) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4309361) (leaf 4276599))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4325755) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4424093) (leaf 4522397)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4473287) (.fork (leaf 4538825) (leaf 4506061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4456951))) (.fork (leaf 4424189) (.fork (leaf 4456959) (leaf 12214951990)))) (.fork (.fork (leaf 548875) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 548883) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 136350985551916) (.fork (leaf 136351119769646) (leaf 12214362166)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 136351656640566) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 876611))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 136352864600136))) (.fork (leaf 13691150412) (.fork (leaf 136353133035596) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8cc00cd0fa683d301d361b4c0b4d01a687530353702a60ca68253402983c9b07260326869302937809307134189a044c084d801307e341f1a078c1b8dc1718071a1d8d06c602c6c3318131a018c1e8df0746034686a341518051b0e460646812341118011b87c303c340e1a1b0c0b0d80c3074341a180a1bc3218121a010d0f060706c0c18341a0a0c020dc3818181a040d04060006c3fe81fea07f41bf5f82fd00fd43bea0df405f5867d027d403ea1ef40ef5c0de835ea0af5017a0e7ac19e809ea18f408f5e00f41f7507ba81dd06dd60b7403750eba06bae0574197504ba805d079d60e7406750d3a053af809d071d418ea04740875801d07ed41f6a07b41bb5c1768076a1db506da02dac3368136a01b41eb5e0eb406b50d5a82ad00ad61cb40cb5025a0c5ae08b400b50f9a83cd01cd61b340b35019a0e9afe0d3405350c9a824d004d61e340e35031a868d028d7011a0e1a830d40868106b001a0fea83f501f5786f502f5407aa1dd40dd581750675413aa01d41ed5c1da80daa1ad5056a016ac39a819aa04d418d5f046a006a87d541ea80eab0daa05aa80d543aa81aab81550655412aa01541e5583950195434a814abc04a838aa0c55022a042ac00a83f2a0f940795c3728172a03950eca06cac0b28332a09940195f87a503a540d2a1a940a9580a507254192a04940895c01283e2a0f15038a0d8ac1628062a1d140d15e05141915048a8045078560e1406150d0a050ae02141c15060a81050205600141fe507f203f2f86f902f9407ca1de40de581790679413ca01e41ee5c1dc80dca1ae505720172c39c819ca04e418e5e08e400e50fb283d901d961b640b6501b20eb2e0d6405650cb28259005961e640e6503320d32ff053201328719418c808cb0432003287e941f480f4b86e902e94074a1da40da58169066941348034bc3d481d4a06a50d520552c0548394a0ca502520452e00a41f25079281c906c960b2403250e920692f814906494124a01241e25838901894344a0a240225c3848184a042504120012c3f881f8a07c41bc5e0bc403c50ee283710171619c409c500e20f62e0ec406c50d6282b100b161cc40cc502620c62fc1188018a1f4507a203a2c3688168a03450ea206a2e0544194504a28051079160e4406450d220522f01220e22831140888108b00220fc283e101e170dc205c280e143b081b0b02c20cc2826100617c3d081d0a06850d420542c0508390a0c8502420442e00841f05078281c106c160b0403050e820682f02820c828241402083c0b0702030286810281701020e02830140808100b00020ffc83fe01fe7f0dfc05fc80fe43bf01bf302fc0cfc827e403f03df383be01be435f20af802f9873e033e409f031f3c11f001f21f7907bc03bcc36f016f203781d79c1af00af2197904bc00bcc3cf01cf206781a79f053c013c871e418f008f3043c003c87ee41f700f7386ee02ee407721db80db9816e066e413700373c3d701d7206b90d5c055cc057039720cb804b9c3170117200b90f9c079cc0e7036720b380339f874e034e40a7219380939804e078e41c7206381a39c147004721c39061c021cc107000721fd80fd9e07d81bd905ec80f6077660dd805d90cec04ece01d81ed9076c81b606b660ad802d90e6c066cf81360636411b200d81f5983d601d6436b20b580359c3ab01ab205590cac04acc02b03cb20e580659e1a580a59012c87160316604580859002c0fcce0f9807990dcc82e600e661d980d9902cc0cccff8266006643d320e98069986a602a6405321c980c99c0930113200990f8c078cc0e3036320b180319e1d180d19028c86460246601181e19070c818606867050c010c8706418300833040c000c87fa03fa7c0fd037d20be901f40ef4c1bd00bd219e904f400f4e1ee80ee9037486ba02ba602e81ce906740274f0c740474803a43ed01ed303b40db482da00da70eb406b4815a432d012d300b40f34839a019a7e1a680a690134871a031a604680869003487ea03ea703d40dd482ea407503b5306d402d4866a026a7806a07aa41d5206a81aa982aa00aa439501953812a022a401521f280f2981ca06ca416500653e1d280d290294864a024a601281e290714818a068a705140114870a4185008530414001487f203f2781f206f24179203c81dc983720172433901393807207b241d9206c81ac982b200b2439901993f813206324119200c81f4983d201d2436920b480349c3a901a9205490ca404a4c02903c920e480649e1a480a49012487120312604480849002487e203e2703c40dc482e2407103b1306c402c4866202627c03103d120e8903440d44c151005121c8906440244e088800890f8483c201c261b080b0901840e84f0684028486424121002130f0407048182068270504010487024181008130404000487fc03fc7e07f01bf105f880fc077c60df005f10cf8827c007c70f78077881bc435e015e301780e78833c013c7863c023c401e21f700f7181dc06dc416e006e3875c035c40ae219700971805c079c41ce00ce3e1a700a710138871c031c604700871003887ec03ec703d80dd882ec407603b6306d802d8866c026c7806c07ac41d6206b01ab182ac00ac439601963812c062c4116200b01f3183cc01cc436601663fc06603a620d3102980c98c126002621e3107180318e1a300a310118870c030c60430083100180fe8f07e803e886f4417a007a30ee806e88174433a013a3807407b441da206d01ad182b400b4439a019a3e04d018d10468803407d460f5007510da882d400d470ea806a88154432a012a300a80f2883940194786940294404a21c500c5181140214400a03f2383e401e4437220b9003918764036440b203323f04c800c887a441d200d230d48054880a443920192381240224401221f100f1181c406c4416200623c3a201a2205110c880488c02203c220e100611c3420142202110e080608c0820102200101fe1f07f003f086f8417c007c30ef006f08178433c013c3807807b841dc206e01ae182b800b8439c019c3c09c031c208e100700fb0c1ec00ec21b600b61c06c03ac20d6102b00cb0c12c002c21e600e61fc0cc034c20a6101300e30c18c008c2086100300fd0e0fa007a10dd082e800e861da00da102d00cd0f04d000d087a841d400d430d50055080a807287065002508228401403e430790039086c802c87c06403a420d2102900c90c124002421e2107100310e1a200a2101108708030860420082100100fe0f07e003e086f04178007830ee006e081700670704e000e087b041d800d830d60056080b007307e0cc004c10c608230003061f400f4103a086d002d0701a00ea0835040a80328304a000a0879003907819006904148202401c418310011041080008387e003e040f021b800b8180e0076041b000b03e1980098100c087a003a0606801a81054080a007207064002408220401003e030780038086c002c0780c0074041a02050019018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33c104a18d7265fe208b892e4c25743ea60a4307218398a439308a7045e4fb263d6a08bc9764c9c442ec536c9856c8de443f0608bc9564c27f46f6132c9844685d42459317311e64c2a4411812cc984008228416423e009c64cf2841c6528c986c1822f261930e9d052e48326191208d305328399411920e33063d828ec3ecd23498f6d8259a7a93080104ae82da42ed20be705808f1c478621723135087b2a6c930b210740499262e0e1f070f6d8376c1776096705c3881045ce1244991188214a70931ed305918938260931f4b1c1848126100238a107404be262fb61fbb102049e262db60bdb0f6d85f6c144e0b6716c04b6263ffe0acd0666832fa73131fff04cb827341cad2189859888fc42d8d2e899e20831726d13094d05618ea2619ea3b110bb14ca261c9a26311d88833d259130b390b9c85c8c2ea138898fa982c8c67822aa10f694fc2616560b1b19e0822e24e130e0b05cd4ec261c1616cb1e184cc2678621f089184c2cc42e6209d117184d42618020c8904c882a446ee20a65046482eec3f761edb0bed85cec17b6220985988f0262da208c09604c200412ba0cb50650827742e120b1b1ff8c382c3e952ff18b9085ce26fe3095d04ee8cf0413fa173899f8c2cc447e31edb0b9d4f7c6191217310b9d87cec3db60ddb05dd82b1c1192081d0f864dbc666c21f3a9378c7d4c3e660b110f644cbc61b4a0a989178c322419f20d910b9885cec3e761edb06ed82eec14f6227104644ddc618020c891f3887b6c2e761731059882a4413a216d10464823043f7617db05ed4f9c66ce20c889738cf0041729367185dd825ec1192099d04e883aa244e3081d04144f1c63eca16e504d48f0c43d960d0b052585cac2ea23e0097d8c367418b937b1844487ce42e7209290ba84cec61c160a0a91d8cf0c42e113db186388b6c61d021f710fc4496c61c16095a9cd8c222412ba1f5305218390c12860d5704bb82bbc1cc60b9b0fcd8382c2e160a0b0b6582cac199628311e1885c243e120c710fc4838a4145208b89998c3a0419e23d318fd887e225a631ed3054585d6a4a6317090f84831c462632a310fc4484c63eca092504f44b8c6132208c89b18c342c143526318b918393416c52a318fb88c8c61ce20e809118c2f8c3da53c31844487d94175209a90fc44e0c618e21f089418c20041cc2176107404ff46122a0ccb0b85831aa4fa30d5d1a508228c792133d1844487d944e821f8905d485c243e960ccb070585c2c1636095b0fcd8b4824da30d5d0fda87e8410060c4c9168c357414fa3b509668c200410c2096107404e3463eca1fa905a687d842e120cf51ba8c2b2c11161f6a9da8c25f418e52b5186ae82e544aa20ca306268380c18f1255186008357411a608bd1128838cc6b220aa5061a87b6454a308c106d082ee244a30c0105518313415e60ba106d6821d250a30b5905dc837643db13f9186e1824641471379186ae82b643ffa0b5895c8c2d343ec22c911448833d25b230b4d18c84d64611a61fed0fd987c3253230b1b04ee4c6464e8226c116e08392c2e960e0b054582c6c12b6085b16904f24618060af29648c7d943f521f6105a6820c25123176b0b858352a41230e0b04d54fc4617860c729788c39743fda2e109388c23d476231f9b0b8585daa662309dd056185d8a7a232c8104644b44611920bbb063d87b6c14760a270fb3829745c230e9d07194d8462dbe0d9104574e846191208d30fdd85e1c124e0b671cb08232414ba0aa906ce82e5410e60e3297f0c5ebc1b221fbe93f0c3a4413220aae95f0c32242e62173b065d87b6c10760bbb06938d58253c317db0bc382e5243c30c89046985cec19761edb041d82eec12ce0d270464838cc1b3a0a5c9270c5b64117138e18bed822ea51c30d6507194c38618020d5d072a835542dbe081d072e8da841a19336186ed82b1a46c317db0bc34f5862fb6092696b0c36741c6535618464832a414b93961849382d9c78020e5c90b0c7b6c100d3e618644822ec3f762a0106984e9862fb60cfa9530c30041aba0e5d05138389c124e1edb06ed85f6c2e4e17c7053385d4c1aa60bfd045e8395416aa0d2c91d0c200411121f65074087e243e420da904184c6863eca0da506a2832125d4308d505064da864c420ac69350c342c2e5617389550c7c6c2e160b5a9150c988414f53ca184b387b6c144d34a1874e8228c189938a184ae87d4c14163b2113604fc8612ba1f530b6589d0476430e0b05218390c4201232184ce831327a431fa50b9c4b4864d022c209a90c257413ba0ab5194085c6a624308011600822227c430801063088a026c430ddb0bfd498861bb60e269d10c20043ffe08b5065082c7416512c2184ae87d4c40420e4319e08fa043da520218fb2825743ea6096305b18290c578309f30f694cf0612ba1f5307218e9025b830801044487d9441820e81062883184106227810bd487e224d831f6504ae87d4c14160b0b06458382c2e160a8b05cd82d6c193621409060c22241ac2338113c087e224e831f6504ae87d4c2d9609cb06e58382c2e160a8b05cd87c6c2eb62141934087b4c13e63e8105b18e906124609dc9520c22243ffe085f0fc44f106133a08c89620cd6042eb13441844e8297248830a5d072e8a106133a081d04644810619120c690734823226f0335810ba949e063eca0da90728820c267031f650bd48284418612d819e00829726b030d5d0bc18260c11792981844487d4c17121ed29f40c7d9413e60cc30bb149a063eca1ef3059182d8a65030d0b04b548a061ac20e809e40c5b642e712c818f6d82eea690309dd07408e20619360a8b06454c2061586080c9040c360c19b13f0185668ec025e0317db1b80c2d9c78023b01845d87eec124e23018b9882cc45a030c89052e83974195217c904644c4063db616da9080c2e6c12c53e018fb2839e41671360185cc823024c031fbb1d00c2cc4540309d104644c806119222018668823027803340104694b00650020e809a00c5fcc10160e329c00c222450030b0b0b858272c3f11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba50f824af5618020c890b6d82eec118208c906608e65273ab0801050583a042e320af1158a4bb5616b62f849b6ac2d3c10860c0106ae823a419d20b4f046c82db449ab1f7b067d82bec3db617db041d8259c124e396107338ea5256ab095d0fa982af43d7a0d63059185c8c3da60bf506598c20242ab095d0fbe832625cab0e4b05a58382c1116095b05358be1412293c55840083a041932090b0685828aa50ab0a0b05858322c1c16170b054582e6c16b60c9b17c28cc42472b095d0725893141c160ac314c84e6561992312094cac20041d020ce105058382c2f1536958b6087c224d2b0e5d1d4acc9a414b92a958fbc833e4125d2295840087d9415e208f107408c48414160ba91a0a4825614160b0b070585c2c3e9609cb11d84ac56115609ab0b7c87c127a2b1f7905774b4561002171b044d8326c1a16088b0545836ac15560c8b1d0a4985673ca08009d0ac3a042df20af10f824885617523c15858d8c394682b0e0b1824490561aba0b6d072e8297464d23fe5874182e0c117937e58609822f24fcb0c0106ae8234c11d20ce90b7482814108a081310224e796141637c907404c79645420c5c90f2c20043ea61fff0b78820241d0216d50fba87cb479cb0c2d071682ccc1bd924e58b8487c2419e225989872c222416361f1b070585c2c3e9609cb1d324ad965062388116e248d9612ba1f5305218390c1ac52565873885b545b31296585ca8361c3f0e1edb041d8d6a4197617309d32c7e2478620cf10b844899611f20a8e9e32c34a419592c65847c832ba68cb1f6504ae87ffc2de208b5052885c243e3a081504d682d8c11fa1f1299d2c200411121f6504ae87ea4764a0e0b072587d2c1ad60b9b1648830c419ea08f50f9087b041d0231210645828a412a20a8b0b848326c102a3bc5056a82d8c19fa35209d92c222412ba0a0b0b6582c6c12b61f8917c28b0941a96174b126285c2c1516176b042d833d411ea0b631112c36f419fa09dc9612c200411122c9106188214414520e810f6085b0419ea375104844ef1612ba0cf5047a82b543e6a09dc96e2c25741106170304ee4e71610a21f8894e2c222416361f1b064d8382c2e160a8b0fa58272c19161f891e188a0c419e209089262c392c2e960e0b05458256c10b62a4497a2c30041aba08e9067482d62568b25b106b54cd164e1216ca91a2c357411a60a9304c9838cc117a0b670bed8229a428b1edb0b83828125c8b0e0b06858256c2f362a4597c285d8a648b17db05b34891616da0a0e9e22c3a7418b92c4585b3838cc124e30c89c22c36ec1d0e0bf106224811615260e329fc2c2d9c1c652f858fb287d4c3de62bc09dc2c7d5475112b8584008222412ba1f5304698bba415be383906368b5e41ada0e6d04ef883e455d20b9504d28299418ca0e65150c835bc3f2235f906818220c2e0609dd058d85c6c3e360c9b07058342c2e160a8b0fa582e2c3f96172b068d8272c1a560b5b06458f0c4506223f9066487e2419e20b290484824741a3a0e710f6983a0412663a210550838cc16320967066c8cfe63db61f7a91fcc83241266388912704d7e619121f6512dc8205459f208c905dd87b6c1576170705b882e544192081319d48341259f31f2515d482e542e620c651a4c835ba41f30d870fc387b6c10760bbb065d82cc42e622ba91500832225af337011fb485f6c2d760cfb04438299c42720d150632839941ade28791a3c8340c16a60b85066c4d1e63eca25b9040a8dee250f320c904098a4e416e217ed15304dee6191208d31a4c85cc4139217c9149c83974102638c892dcc7d943ea623d90f79827cc1c2a1ed304ad82d6c2eb60e0b0b8582a2c3e960b0b06e58a0c4100208890f8485c242f6222391b808fda42fb608870533884e41a2a293904098832419923130949cc354c1b0a0e04909cc2e543e4a08a510f082cc413a20c8916888234a4473088907368277c18e20cf10fc44e0e63eca0e7906b7822bc18ca1725074c82fa4172a0b591d3085e1a47b30c8919f48a8643f22275906328fb6411923ce918544fb6611a60bbb0bdd831ec3db60ddb051d8361c13760a870fb382e54114a0e3305498dd6417e20e9907224dd661cda2d6893acc32241ade3c99046482eec2f761edb06ed85cec1b0e1ec70bd385cc455d2088904d182e54134a0e65075182e341c3a089d04ef821b45332361104a68fc8471423c310fc48a0c467a216f11024833543f622d99867a8dd443e1125998b78839c4624129998fb2826a419e20b290be587f2c1c160d0b0fa58242c506217089e4cc7c9449d23499846985cec3e760cbb0f6d8376c1076096705638239c3f0e0d2705ca839941c660c1d04098397445d20c7305d685b7c1186094d0faa8e28450623a88950cc322413460b310b9d832ec3db6083b05dd85b1c174e1f87046487c94172a0c65073283a8c3f1933e986448299413a20b310b9d87b6c12f616c704b3891a43e52178c9774c2db471d136e98b9a83a024dd308c90f6882cc255d3172504574cba617d208389174c26441a193ce98fc3820ec197624e995d485cc271d337010b7a85f6c2e8d20e986e882cc27ed30d870fc38211c3db6083b051d82eec19760b2711804b5a611a60bbb063d87b6c14760d87051387d9c172a0a5d0452832741c652a6997888297264d308d30ba982d4c1b661f730719491a611a60b310754832ec1b3a083b071987e1c114a0b949dd4c287418b92ba98748822ba67530be9045748ea6183208bc9ed4c37f43f192da99214823026b530c01064485b6c177631a984608224411913ea986008276c3e0e08c10fe085f04180932a98b6882cc245530b950732838ca595308d30414831741d4a2e109454c30741c6530a9864487b4418ca08c91b94c7c941729272986e8825ba76530c01064483574134608a505ca8299411920991044885f2411820c730b6d8208c3db60c190fde87dec15b12229844487d942f520da90fc4490a6191216db05ed87b6c2fb6173b13004bf266b9208009be4c200412ba1f53059582c6c13ba) (ReplayFast.packedGroup 6 0x16c30faa82dd45e8634c29961c382c2e160b9b05ad8fd0a69870d6b0bb58382c2e16095b0fcd8fd0e5f0a0b6297a1c25743ea60cfd051182dd4568a1ed291a1c319463993d4384ae833d4444a08f492a1c277414461ed294a1c200457220b211c684f90e1aba08d305a187d0c3f713a4384ee8288c16c5324384ae87d4c1a460e230f698fa0413b9384385d087e3250870d5d046985b8c3dc60d5297c1cd60415b137838f878323c77070bcd126e87bdc18020c890469827dc2fee170f0f6b8279c111e0c0f06058e5f410920cc907488ccd42e62173b0f9d822ec19762f3d0f6d8376c2fb6083b0b7d8241c130e08c70b6385c9c12ce0a7b0bfd87c1c134e08e7053387e1c1a4e0b951e1e8274c12660c1d04148397418ba0e6d070e8243c7afa22fd063282fdc3df239fd155a820843d72093905e18383c2fea094d0faa87e34126a393c9cfec30041aba08c10409828147e220e190bfa822f43f6a0ca30fc648bf618020d5d0469827642eca0839071c8aad417860e7d04d9823042fea08bd04c987ed47b5209529ebec30042da20dd11f5a8230272fb0c0106448d1f4172a0d870fc387b6c107616db05dd832ec11920b311b9a8880268fb08d31bde8c774166217311bee83644707a0e329bdec3004191208d304d18274c6e7a2e0d0b94822a415520b310b9d832ec3db6083b0b6d824ec2df608c70b6382e9c1a4e09d9062e87fb42f6617f5193a82304109a26d107514bcf61a062f1c9b9ec3224666a08c905dd87b6c2e763cdc9e9ec2cc42e62373507488c802727b08890fa982dd41ad60e0b0b658306c12b61f890f69827c41a2609ac9e1ec234c4bba0e3304ec8cad2707b0c890469822a419e608c9129682eea6fbb0c8904b387d9c3db60a3b06c3831ec172a08a904644977611a63e6d14708abb263bb0c89046985cec19761edb041d82eec12ce1f871aa68232279bb0c0105988dcd4781124dd844a8345413ee0c0f0f7b82a94194a08d31eae8f9b44eda23ed071948d761b8608bc9eaec300419120d5d04698fa741c1e0d910b9885cec3e7608bb0f6d8376c2fb616db05dd85bec2d8e172704b382b9c2ff60a670464827641c660d9d1bb8827444fa208bd1fc88370c11820a3905d0831f41afa0c4d0bb98254a7d3b1ff506448234c685a2aad071983a7418ba0a1d0fe38209c3db60ddb05dd87cec7401209d8b6d82eec64012f1d8600835742e7608bb0f6d85f6c2db61727067d8336415b21fe90bf4822f43f3208c09f0ec2f6c19f60cd9056c8266477e92a1d8b9282aba643b0c891276832947bea17db05ed8a4342e761f3b10f087b6c1bb60d6d05dd8209c11920a1d17d848fb61ba20e9d0598893b414ba173b065282db43db63e7104a385b1c15ce27d111284abb65c1a0b9514b287e1c15a2083b1656493b641d2173b0f6d85bec100e1ed906e882a8c10f1276d85138c40440d92b6d84b387d9c3db60a3b0b9d8289c18f623009cb6c25743e060b0304ee485b67d9a1ed69f36c259c16ce1f670f6d85f6c1476173b05ed831ec63e92c6d8400822243dc209e1045c4a1b63db61f7b17a2481b6144e0d270f6d820ec17760cbb18fa4aeb61d3a0aa3042648eb611763df504c885cc26b5b1f650fa982cac12b61ed3059187e9411712ead8ff4822f26d5b0e5d052e85fb45c212aad8693882b4107616d11656c32ec166134ad867d8b8b42fb609d1045d82cc2415b0a27069387b6c10760cbb059885cc413a235a89196c300415b20cd90fe08d8024a5b1edb0fe38289c7751312d860082a4413222da89716c32243ef60cfb0f6d85f6c2db60bbb045d883d41191342d86448259c16ce1f670f6d85f6c1476173b05ed831ec779b0b31107a8a802679b0c6506e883a6418f233f10403497363ffe0b29075682c72639b172505f488a327d9b08010444822c419620d089d66c200412ba1efd0b82827741636171b07058342c3e960a2b064c834842e112f4d859a85c726e9b08d304b382b9c54192b4d855c82d62669b08d30bc382d9c601a0b949aa6c38cc16ca0b949ca6cd1d414b9294d874c82112629b344d0fa94853617761fbb043d87b6c2fb6083b0fbd82fec114e0dfb04ec8e132689b0b2b04ad893d2709b250d06ae4a13619120d5d046985c9417d2228d04b28359418ca08c905dd87eec18f61edb0bed828ec3ef6170706838229c3ece37910f7c838cc117a0a13050248a361aba0b9513248361c2f0e1edb0bed8241c2e4e0cfb05ac8de4415b20e99045e87be4461b087d05024f4361aba0cfb04538db224a1b0be91c3a4e4362da23cc89486c3004166237351f06c2b4411812e0d84b287b44172a207505984a83615e60e329906c2eec18f61edb051d8289c3ece280c9c06c342c1195280d95348234a601b0aa50719480362e4a3ff585f4830e25feb0b9b0bb14dfd616ce28a91cb04efd62fd208c095fac7f24172933f58bf482d6247eb0bd10fd04f7d6191208bb0fdd89ba24beb1ed104644e7d6172a08a507194c7d618020c89059885cc415a21ed118d44ebd63ea61ecb06e58342c1516172b0bad893d63da638f58fb282c8c7a4130f586c885cc241eb0c01056682cc42e6216d104488230256eb1f5305cd87e6c1c16170b04ad8396c4891397585ca85c94195d317584cc8336242eb0d99045e4f9d61662087910b085cea4ceb0a910b868dbc42e6132759b9a832443e763621071c4d1d6164e0a3b04234e1d66f220ad910da830e240eb1f87041d832ea5f6b0c890469827ec3ff61787049382d9c13b20c3905ca82aa416ca0c5d0bd9838ca436b1fbd045e4fad613b22ab4975ac35742dea17fd04fa4ead61ca21f88955ac9cd4180132b586448357411a609a304e9833cc18ba17c9040e820e41c720e7d0be14dcd619221730939ac5f0410420838959ac376c11f53335864485b6c17b61edb0bed85cec3f761731189ac3a44119121359ce283a027c6b0d470ba387d1c3db617db041d85c9c12ce0927073389052686b0b2b04d58316c2e7208850f8282c8c3de217129beac7d9411e2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac317fa4916e1d4238429c2dc2b346859285b8ba588e5415160a23042d82d8a6f370d1d072882ca27737080104ae82da42ed2314c9ecdc25742d9609cb070585c2c17361f1b1d214866e1b2631729f4dc7ea41c112e9b863287e126d370acd1dc149a6e3dae216d0fa58382c185609ab158d82fa44e360937063283a64639a0b591e0088d243ef5271b86428eb3471c52b1b84ae82d7419321f05049b83194181631cc9c8dcc46c44363a8a988dcedac159a2e1a9f0dc8bac3ec92e1b9e0d85f6c19f608a705338ad2c443708f9041b4f06e3f76092705b38e58414ba0ced18b5836dc158609d5061687fac5c8a081a95f5c30041aba0bdb067d85d1c114e08bd175a8360c3dea17b5070182304144208d89375c7d943dae3ceb127588bae102a2a6a9e75c7d9412121fe50584493ae3e960ccb05658382c2e16088b058d87e6c3ed6394a9db5c29346ad61eb714b585f6c2e8e246a9ab5c25341b6e0af912314a5ae15f2218a98b5c32247b5608d29f35c5ed411812e6b86da82ed4117a083504604a9ae3eca0e1517c28256c7fe2216c9a35c5f6c48d708a705338caaa50d70c89046985c9c114e1edb0bed8289c3f760b671cb0829747b57081d0ff68b584119125ab845e820d4776529ab8fa985b4c1aae097712e48cd14786126ab870587d2c5557383112724caae1aba30ab1f4585d4c3dea09f50601825f4117930ab9ff28357241570801053082d841d01372b86ae8234c13260a931995c22f43fc60e329e95c2224153e1eb704cb87e2272571fad05368243a62571f650fd48b3442e112e2b8600835742f320b991515cf62c1179322b86ae82064183231cb045e4d0ae1aba0cfb04538f43477962eac9015cc62c11a53fcb86ae87ef41cfa0ad893e5c7b643f713bcb86cc882025797285504ae4cf2e1a160a4a91e5c357413260b530ffe829124b970e3304098381253971fb511fa4c72e18021fdb057d823043f320cd89365c33ec114e3f4a9565c2e5465970d870bc387b6c2fb6172710654932e11a60cf304798313261972f4b0fa94832e19f63f4b85338ad2a5e970b0b1f6185c2c1a463bc295a5c35746b023fe305a983364140608bc92a5c5ae413b1394b91e185d8a529717db18a5c22ec3ff617870718820e42d720b949d25c7e0c51912a4b846985e1c16ce354c9e25c2fa42e4a0a049a25c36bc1b22358b0fa685cc260970e3314368259a7f17172506d74be2e2fb6178705b388aa277170c1d04668e5826717172505f4830127b170a1904604b62e6b020cd89ac5c5cec5e3a1edb0b938d60263170873050e4862e139a37009f45c299c62e60e8305a949a2e1afa08bc9d45c200411121fff0458832c415620eb106c482f5c10ee0a7706bb823dc1a020e891ea987adc16da0cc51a858f004119a342c9a85c257454e60b6305cd87e6c1c16170b04d58306c16360c5b0665827742efa39f30f6b8ce8c401617b70556838746385200b99f983214126e0d9318b98efce139a2bf38bed8ec0267e71f6506ae83514126e0d931d79497ce2fb63a109cf9c25741c2616fd0f7e87b5c674638e304e68c3ca75e7084305a98219c1cce1edb041d85c9c15f608bd060c8be0a61e71f6511b98adcc195a0e1d18b98f58414b92b73844987d1456e923738469829cc62e617db05b38e58451523a1098b9c3574114e0a67045e82d4c10fa0d529d39c7b6c2e4d2a7384ae87d4c18462bb3047e839cc13ba0b1b0f8d8382c2e161feb05cd82d6c704617629dd9c26d411812bb399e985d8c5a6608cd04ae87d4c416609dd0bbe8288c19fa1ed306ad8342c14360ead0bdb822742d6a3433052e8289c3db608c70b6385fd4171920b38fa985c6c3e360d0b0b858286c16b61ed306b982ab465c52d3384ae85b0c1b6e16cd1f198277444660b1a9f19c25742efa0cfd1a1985edc1d5a0c1b1119c382c3fd633929619c7ea43fa1343386ae822742d6a0a5d05138249c3db617db0b9385d1c117a0bd50b7a4cf4e12ba1f53046982e6c3f360e0b0b85826ac18360b1b04ad8332c13ba33c119d18288c19fa0afd051b826143da60ead049b82334126617b706328227414ba0a270f6d8259c6e9a0b9307194f54e12ba0c0b1649827741636171b0f8d8382c1a16170b0fa587fac17360dab050d82d6c2ec60b6305628814c3dae33a3056688e4a40a71f53073685edc67261ed30739835cc15593393941187d4a47273b010bed8964c4526299292c9c7d941a8a319294c9c32146327093706ae833ec114e0a671ff18d604117a099305a948a4e3ea60e731c114b24e2efa0ac504ae8c38c2ec60b9b0fcd8382c2e160c4b049582cac11d609eb060d8246c1996176b1709833f411fa0ead0bdb8f84e1cda22e29709c35743dae33a31e718fb8c1b6e0df50f668ef8c760217db067d8229c14ce08bd1ff1c35745f06358106be85d4a77c7095d0fff839b42f6e1f3506568b68c1d5a1f1d0f7e82a3479020b509f71ceb8c1cda17b70f9a8938a75c724e30f9a8cb8e2f6e22e3844e8c70a79c71f650fb087ea4121124e38faa82dd271c71f6506a287c1261c7095d0fa98c28c4b4634c305b182e6c3f360e0b0b858312c11d609eb060d8246c12b60cdb066587b4c5b4617b7073687b5c674628630b7e8db0c1b6e1ecd1231cadb4555a280c9431c7ffc16e620230b8e823d43ec236c306fa8cb24151933a38fb2833942dca216c96d1c7cd412260eac92d1c25743ea60c2304918288c15fa08fd051b87b4c1ab60d0b06d58b28c150a38a29651c7d9419ca09851c51c24dc159a33cc9851c7d943ea616c30f99834cc1b6e08371c918a48c12460a370f6b83514468609369c91c848c52470b6317e185e6a4247095d06118248c15fa08fd051b85d34145a1feb0705826ac150a33cd049b4e08e3da628238f99834cc145920238fff87cd45e992fc386858206c145927c38b6187b4a77870b5b0f694af0e5062170e99e1caab41cb923c39ea182d8a7b870a0b05858382c2e160b9b176a85d8a63870acd1556829727d870a0b196182c2a6d87) (ReplayFast.packedGroup 6 0xa6e9647c7d941cf20a6f05978a23e158a0c0b1d634823e100208890fb288bdc3e6208b1065882ac41d621ee705eb85cdc196e087706bb823dc1c020d010f6b8f86c7dee0969057c8c03c1cf20c15057285f94146e0837066289a6a601f20271d4582b0c11aa176305cd85e6c1c160d0b047582c6c10961eeb060582b1472360e6d1c6b85eda7def1f6506bc87d844dd526f797c28256c55ef0e0b06b58ec9a45ef3e6715cb8b55c15f20c010fb28357412d23a770ba087d042eee0af704eb8a0c4444e0e79071b830dc159a0dd1056282cc42e7608bb0f6d85f6c2e4e0cfb1ec34e9de198a2c76953bc23ec16b1327786b68ff6a44ef17e90648824e258ef0c0106448e2dc1a820b4105f085f843e921f570b6b8379c1c6228310bb087d542e7608bb050582c2c19161edb0bed8382c2e160a8b04b387e2c1ad616eb05758326c71ae3c01042b892de1cda26ca9c5bcfcdc191e0d0f0f878da6a7e6f1f65141885d8414160b0b06458889c1c16170b0545839e43f160d6b0b7582bac19362fd71a1b85b3c3f9e0e2f060587d5471ae0ccf07368a25a686f08d314eb830cc18161f551c6b8f84c12fd2fd786008357412aa0d5506b787d5471ae09df056683744113a39d790c485e3253af08d3116b8ab5c3fa60c0b0faa8e35c45c60b7e956bc302c5c2e2896916bcb35c181628d6966bc39b43eaa0b7f1c6bcdd5c16e928d78faa82dd46eae3f578736831fc53cd375784ae834d43e6a0bf51ad38277246af0c01126d835725aaf0c89046985f143f8a0897045b8293c193e0d5f046f825a415f20c0b056282e541b0e17870fc387b6c2fb6083b0b93833ec6b022f9799158be0a6f2f0bf51ad349e5e2fd20c91041c4ae5e3eca2ae7053c839e4182a17e504b48302c632d299791a485cea632f0ac5124b8b45c6a2e2c971e4b8945c1bce0c8f06878d25a792f25170ffb4b25e4a2e1f0e9a4bc945c4bcd2497928b8275a712f2bf305334a25e7e2e0a4f19658a45a7e2f371717ed4bc5e124e263a9b8bc30041aba08e917a289d6c159a25f3067d4b45e4a2e1ef69a8bc303c4a2f1f5510d3833d2522f0c89046985f143f8a0b94970bc322411a6176d0fb685b3c17be08ff057f82174124e17db13654e05e7c1a0e30940bc7fec4ab60ca50748838e25fcf170919f387c224fcf0e311c7089b2a57cf0e99174d4cf9e100208890438829c45b6135e7937385c224bcf0df71cf3ceb1c13ed29e78fb78eb1c1d5d21e78400822242de233309b73cf4c41d0126e784008b29c11112ae7840082574444e336717c28256c16b60e0b0b85835ac3e360cf5047a823544ecf0cd504ee832d41d01336790138ec9a46cf0c89046985f143f8a179f05ca822741cda0acd1ca64f99e10021f6506bc8889c7c42386710138929c19ea08f5066a87c841d0138678fb2838545f0a095b0bad8382c15160e4b06b58372c186208f5048883844474135a7844482b0c61022ea10b6483442434f08010444835ac3ed60e0b04458282c2d960acb0b848b29e3e1225651ed84929e564e22290b658272c1c16170b06b582e6c3e36394a9d93c7d5419e92b279e5d820c2664f2d2718658330c7b852d2794188989a6a4f0d6b0bb58d30c1c16170b058d8256c3f3632429b13c5f8c2f7926278400833d411ea1ed51b744889e7b8616c30fa982c2c57963ec30b858288c7785202784ae87d4c1ad6176b1a618382c2e160b1b04ad87e6c2ec60ac30b618950a738f08011418833d411ea08d5066a8b0241d0126c7859a8d202758f39471ac58be1c3da2096507188831c2fb60cfb04538e61c488d20c786bd8281c2f0e0b6714c382e542db60c3b0fec87b6c14761f7b06538be0a728f0c891ac58be1c11920ca50748838c415a224470bed827ec3ff6178705ca8952c65d12447860082f6c19f608a7046085fa45f052f8786ae82eec3f761edb0bed87dec114e3d879ac08be0c19b21fe910ba4e61e6b02317494c3c30041912340706b282e54194a08c90f68826741d520e31172d85f6454a134878400822243eca1fff0b8087c0415c216e106f085e242dce17e70b8b8325c18ae0e5705ab8335c5ff60a79073c8385c182e09691d034d81e6b022c3a9303c36444e753a0785628d62c159a290d059887b446669340786448234c1c66334d0552825946db608c897fdc7d9412d230fb0b79827cc3dca2f8504ad8356c158a0e0b068585bac2e560af905668acec132e25bb0b9882cc41ba216d1070b8c4b458da0b9705d18ba84711130fb94dd8e6ec175a277b05b68265a4ef70cc5073687e5c159a307b05cd85e6c3f360e0b068585c2c16361eeb0bb58b1ec74f62ea119dd4e9ee12ba09dd0f9a82dd43eaa33ba963dc25744f7609dd0f9a8db0c6775307b8bb182d8c5b760e171ddd89eee158633ba9dddce2242d8633bb860b82e5c7b77358b187a4b6ee1ba20b3112ddcd62c182d39bb86628c6ea537708f9060b4c6ee15f221bb9d9d8faee15f22fda975dcb0cc3ec936bb86ae8afac3f060b7d04fa4caee2d86285b0f694f2ee1c960d4b0ba5893141c16170b054582c6c2ed6085b11e14dcee2e76273b86e8834c27677385b1e004acee16da3e351a358ec027a770c9104604b4ee62d60a5c9a9dc231c2d8e17f504264a4ee11ea0cf50f8485c241b820ca10740498ee19120acd151dc29741d3a099d1e1dcbd6c11912c3b85a985d4c1aba08d3064983a4c6655203b8b788c8c27fb72f0113654bf6e4d9617db1f8049f6e4f860d629dedc273415bd2bdb98ed8b71267b708890b6585f2c3f1208f105944976e2ee23cea9cedc264c148929db97158336263b70c9b187282a2c5db70c8b14184db6e18020e9118a5838c42fd23e0c916dc7d4c1a460d730fa882ca249b7099906cc8a8aa51b70e2d186dc7c24701a081a9fadc23c42e112f5b9bfa8234a6eb70df90b7c49d6e3eca0e7906c783a3c5e8a0ca507488a52c19f5255b864487eec140e08c904b287b4410f12e5b9ac5832441c61265b86838221c3df20a04992dcd62c1c61225b8b658f66c1c16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1b04c58212c3f56081b063587dac3eea16d92910827748c421f890b8885e941782091505de87ba4164a66218659824b28c430889054485d446b5a1eed0bf1824b2a443095d067e8ab2284430c0104ae8357419820e710b6a823043e120ad105658222c3ed61f750f9a82774197a08bd042c8a72c19460c7904b2831942fe167c19edd824bc475a17db35e0c2f6c19f673c184538be0c6b022357066c5f7061c9a1735047a5b706158a3dbaa6e0c282ccb820b0aaae0d160412c565c1870585c2c3e9609cb3d405a7062e620b3138e0c5b44625951c18fb29db04129a251712f783854182a29aabb60c7d3c10fe66c186008302c8e820bbb0fdd87b6c2fb60d3b0b9d87dec17b608a70b98883d479ba17910fe082b145f0578c187368d102b1830801044487d941c2a2f8504ad82d6c2eb60e0b0b8582a2c3e960b0b06e5894c28e834341056282abc6b163734a5a0cc52ce68317db067d98d06114e2a5ea1a0c3004d48217db05ed833ec114e08c1195485cec3db608c70b6382e9c2fea16d130a0c300413460ac51ac08be0c19b223570fcc85e8473ae1f8d074e83a8ad48308bb0bc382abc18020c890562951041182173105988334462695441864485b6c18761edb051d87dec194e35810b9882cc4666a0ad9045487f6417294f818474833a415d20d8f0747836449702418105dd52e06191226070b9d87cec3db60ddb040385fec10720d150652897d41771458185cd87e6c1c16170b050585b2c199635e6b0c0c879c2e1141818f6d8dceafd03094d1a43897badd031ed905dc53a062fda33bebb40c31ec641a0a3b0fb38f002f5033c31155556a06191208d30fdd8249c4082176d0fb685e72f9030dd11f3a572062fb6088706628f12ae9030c0106ae827d45cd61ef4bc40c382c14162cd0b440c322411a667010bb687db49e0266010fce82a54ea014f0186ca83254ea02179cb380d6c04192a7e01102056c061aba5501328085f6c1b061f8310e450c0648b60c00be80c5f6cba03092705b38f004501975019c3f8249aaa030b6720805940653fe22ff1e008259c16ce1edb0bed8351c114e20fea080cf0046cfd7e0185dd8f7fc3f756e0184698293c2d9e0e2f182559806191208d30bb687db42d9e08ff057f836fc10ba16cd05138249c3db617db0b6d85c9c2e8e28fea200ca10414b978018b6387b1c3db60ddb05138359c5019600199218fb0a800337e50ba94fffe2fb617471bffc210c15e927ff8fff82c3a77ff09951e008259c16ce3dff8f6d85f6c1a8e307e92ffc3274153a3c3a94ffc5b3450d6367f117f85f6c2e8e20fe937fc234c3fe60bf307194cbfe6c920e08917fc2f6c4f1217db0fdd82d9c62d63960947fc3574749620ff86008357413ea1ef505ea85f5456ff3e6b045e4cdfe19120bdb13c485f6c133a1fbb19df8ee2c1191317f844485b2415920c2c973fc264c6fc9367f8fdd8249c16ce2d3b1cb04c9fe159a33c2913fc9efc78ff0acd110f87cba68ff08cd11df8e1fe2fb6287f8ba38c1fe6d763d0c903fc27b415653fbf8b6182bb4101937bf870583a6a4f7f08f90f974eefe17d2172512af4cefe588a08d291dfc249c619235be96dfc3294119135bf97ad8e8424b7f08010444820c418620e110488884d25d7f1fbb178b4dafe41560e59115f82562557f28431df98299a457f08010b8487c24114209c107404e2fe10021f6504ae87ffc71be17950fca8215418aa0a55054b82adc129e171f044f8377c2fbe083f049f833d41ad60b6b0bb58382c1a16170b060d8256c3dd61f9b17c28bf7c14f20e7904b787cbc12d2288e97efc7d4c5d9234c30b618308c3e5e1ed31340835cc1ce6096f045682de43dbe089d04b489ca4159a353b0f6d85cec144e0d3106088303419da0c0b062e4e37e3ffe2d9f06b487f9c2fae1f8f04278393c159e1ecf05e7830bc44ca285e96afc33ec114e2f8292afc3a6418ca0b9506c385e1c3db617db0b93833ec58813a5f904887d2a54bf0d5d05f48de4415b20b59045e83a6410fa265a942fc25a44dee1f6513cf839e47b3e098e93cfcf67c131e2af71dcd85b0c77093d9f944782a3a5b3f1f650fff897bc14ee085f1f338ec7c158608d5067a835ac16d61f6b07058342c111608eb04ad8212c3dd60acb17c28bf3c182a17e51c0f8f87c5d413b1f9c8f87ffc161e3b270fb28809c182a17e5128b4e47e3eca1ef304f982854603d3e1f844487ffc161e1f0912b282b241a21321f99d882e6a443f358b1e6e82cc413a23334920fc2bb4503d381f844682fd2503f17e305594c07e1002095d0fa987b4c444e095b05ad8382c2e160d6b0f8d833d44ece08f492f7c22243eca1f53052c8823c2d8a1ec504e282f143e2e0b370f9b8313c3e3e1f9f072f85d7c13120cd31417835e46ede08f905974ddbe78de08d50bfb820043eca1f610fd48bf3c19ea081506b585dac3ed62943070585c2c11160a0b06a582b2c1d02369506184f1be3eca17f70fb087ea440de0945040a8c6ba40df08011d93835ac2ed61f6b070585c2c11160a0b06a582b2c59220c310b84838446c9131af8fb2893ac165e2a2f0fa2835141bde0c0b0b9282fa4764e080104ae835ac2ed60e0b0b858282c1836091b058d8316c1a961f9b04ee8b244186217630bbe830441c2208c30740824e468ca1ffb05cf85f6c1cda219a9517c7d94122a086b06358382c2e160a0b0bb58e71a505f0969057c8b23c529e37ce97e7c23546d1137cf860582b143eca17f71d93835ac2ed61f6b070585c2c11160a0b058d87e6c1596268f040a838542e122f4f053782004159a0dd112b282cc41d0208bb0b7885f6c496e0b9e97a7c20041ad61f6b07058222c14160b2b056585c245992256507404e53e566a1f0694a7c302c2fee28310bb08282c12160b0b06458382c1a16170b054587e2c1ad616eb05cd85cac1b360aeb064d8f63c3eaa0b751bf882b0c12c617231bcb4f63e3eaa095d05ba8ba3c13ba0ac304b187c8c191a35a69747c7cd47c260b9e9347c5d8c16c60ac319e082cbc758e) (ReplayFast.packedGroup 6 0xb9d0bc687b1c178e0ddb051d87bec1c0e6e80a6c4c234c3fda1fb30486596262df6080737405e6261b0e1f870f6d820ec2df60807065d9ed82831309bf056f97a2610020c01064482574e962174104d8836c417620b81062083924136e1fb726e083a042de208b53f4082b14176e46b13c049ac243f220dd10550838dc3e327b0904ee82b543eea6f0986b587dac1c16088b0b6582b2cf5017b098fb28885463b56b0986ae8234c9c12410907329c8441a62173b0f9d87b6c1bb60c870b938259c158e08e7071987fb4a3625109845e85e6473b5410985ca87e1c10760cbb38b85382611a60d153908834c42e761edb06438259c188a08a51022548261d321f85064382a1c1d0e1edb06ed85f6c2e761efb05039ed82f0130d3727589fdc483e2721120045402618320c130482500261aba08d3069885cec3e7608bb065d87b6c1bb617db041d8251c2d8e17270fd38259c15ce0a4705638299c3f0e358105ca963c41bba087528f8838cc2f260bb304a9547c61d3a0aa30626507c61aba7211069885cec3e7608bb065d87b6c1bb617db041d85dec2d8e172704b382b9c148e0ac7067d87e1c6b020b952c788377418b20c190bac563c61aba08d3045e828d46b220e33074e89f42fee3095d04d2834548ae20e370b8c9c8441a62173b0f6d8261c128e16c70bb28932c10ea177d04fc8e7545a2a0e0b04ee835ac9141457186b2945c42e4e1edb0b9d9c5c6e4220d30a8b8c357411a6358133d88364498e20ddd2e3887b6c3f4e09670bc9838cc3fda1fe304e1831cc12a608e706ed8319ab8e31707060c8301298e30d5d0469822f41b320ca33bd887b6c2e0e0e050409838cc1ace176706ed820ec180e0dfb13e55dec62df6080713e559ec61aba08d3069885cec3e761edb06ed85bec100e0967052382b1c11ce0e330ff6946c4117a0a3506cc8328c3e1a1fb905e187b62a36322d104e187c3283630e4d1a939f702bd63179306be8254a9d631f9106e882a842e320e36a358c362c17165ab187058342c3e961ecb3d4054ac61aba358116c58be0c170a179913458254ae9630c01064483574e6621781041e82d3ca3820ac52858cbd143ef608fb067d87b6c1bb617db05dd8291c158e08bb0493828d4166252a115005ccc6c66251c13fa858cc618020c8906ae8234cd38234ad15568e16c2e761f3b045d832ec3db60ddb0bed820ec2db61ebb05dd85bec100e098704a385b1c2e4e0ae7053d82b1c14ce1f87056295f441182312d35e883744dfa20d1504b28977411921fed1654830847be209b304e182f0c117a1ed93eb08d604d2a16fd1a96882fc4133a2b50abe8c200412420e81216882e645b156bd186008357411a6098105489fb4493a252d105f882744133a0c5d0ff6838cc4fa208bd068c8be0a93a30c89053282324103a0d7116545fb4619121ff1296883454b5a208c918ee826743fda0c5cad68c32241092081d1e2285d92a5a30b9536688f9c285a3209526e088a54183d6cd18644820741b922ca8aa68c8eb4695a17db05ed9cf02b1a30cc12b28826fc169e09b7056f82be4fea30ac52fa8c887c195d6f51857c82b147fb57751870a8be1412b60b5b070585c2c3e960e2b05858dafaa6a309951e008a65c1a617d518469820cc557d6d5185cd87e6c1c16170b0b658332cf5017951851a829f42e19695185018254a92a30af905628ab2aa2a30ac51b6a58546132230e0a0a8c2c6c3e360e0b0b8587d2c13963308ab28c31d4b1820af90605969461aba08d323c8824f41a7a0b430ba1830cc14661f570bbb99144a3c21fbeb228c7fd41ce216d531b090d842dde1f0906e882b2c11161f6b0fba824d43f1a16c70f6d85cecd3814791860083224d5220b4105f085f84102217490fa485b5c1a62173b0f9d832ec3db60ddb041d85b1c12ce0a4705638349c832251e10bcb506463fea08d31406835b4c6c2091715d6838cc3fda170d39b083432d5236291294887fd486c15291a8f090d82c5230c010644948442e821f4106a482d2415ee789128f082edaf123095d06ae8234c3fea0e710b6a9c2843e120e370fa582b2c1ba20e0b044582c6c3ed61f75049a9c8441a62173b0f9d832ec3db60ddb041d8201c2d8e172705538259c11ce0d273c608a0343f6e1f3504ee832f4117a0c37065183664694235810626831e41c66090305ce8345418a63f10b908c3644186d521186008322411a670110bb687db42d9e0bdf062e8289c1a4e1edb041d85b6c19762208b808de784149e0c9f046f917843fea0e71385087c241cde1f4b06e88382c16360b310b9d832ec3db6083b0b6d824ec3d7608070b938349cf18242210bcf51786a3c20d9ebcf0d8784a3c21f4f043f85b7ccd8151e184a68e2fac3c30c0106ae87fd4a9c20e5504aa83554167e70a12370c35bc1ba23611069885cec3e761edb06ed82eec2d8e0967056385e3462d60d0caa70c3004b1c20a4105e690582b1c30d5d046992d842dc609e338509038613de23ad0bed8221c10de0ac51e2555d8619120e5d190691002f6c30d3105dc836443db14b61b1b094d82e6c309c3051a54d86158a67c0b1b0dc28486c356610fb25f5861322081d069885cec3e760cbb0f6d8376c1076080705638349c3f7222e907468317282c308010fb2828041ce216d52e309598617523c310b658272c1c16170b0fa5835ac3fd60e1b058582face9415c6184ae87d4c3e122565385087d2c11960ccb0565839341c160d0b0b858222c1cd60deb058d8206c13361f9b0fb587dd4fb420dcd055a838b4185a0b5d067e82ccc3d860e62bed0c300412ba0d5d0f9a82774197a6ca1046085b6c17b60c3b0f6d85f6c1476173b06238331c144e09fb0653828d4a54272a10437824bc3db208bd06518956ae5430d911f3054a861322081d1174834c4131a0c5cb650c30049f020d5cba50c7d4c3ffe0e710b6a82c2443ca0dcd1e725228615aa1f74b850c200411121f6504ae87d4c14020e710b6a87c2465121f4b04658332c15960e0b068585c2c11160c4b0b65824ac1656)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73f98ffa94782a7f3080106b6839b4ddf20c810f9882f5c2e6e0cb7043b835dc11ee1eb7057c82b14fd0260d906db587e61ce230db073885b5418596ef9b97c85e54156e094f044f8377c107e093f357cc2be4158a3c7eb97cdc9a415f20c012bbc822dc149e0c9f06af8237c1d3e7e8105628367c522e0d870bc387e1c3db617db041d85b6c2e4e0cfb065d969a4fad157798600822243eca0d5d3edc96f641caa095506aa87cf417be0a3f059f839043fba0adf04ef8a0c41cc2176105058242c16160c8b07058342c2e160a8b3f4082b143f161f4b05e5821ac3fd60b9b052585cac13960d2b05ad8326c2dbe3c3117c298464af721f890614833c41a1217b1303c85e94122a0a251178822bac0f30d6f0fa883744ba9239d704d283874533157b9844482a2418e2175106849ece43de20d6f0bf798ee61ba20c6520245f6e618020889064485d041b620bb10bbb826dc3f6e2831073085d8411c20a0b048582c2c3e160c8b07058342c2e16088b05459fa04158a1f8b0fa582f2c105617ab043587fac15360b9b0525828ac2e560dab056d8272c1a560b5b05558326c176e3c3117c298464b2720c090f78833c41a6e1f890ba89f0e4f6731f650fa9881241cea5539047287e943da61eed1378824b41cc617e319e0554e63eca1f53048a8349470915939844487d9412ba1f530684831c412e21f890b7c988e4174a091506428344c16261ed304ee822cc2e662131056a85ef2c4730d37261c9f0e61c6e0dd106329482298731f65102485e941cea0915281c8398c67820b2504f48d89aa073088904ae87d4c2f4608b30b6c822e43da638f5069482dcc3dfa0a98adecd75a4b1b20ac536ec9fa043f7e1f4f043f8887c155d6dd98b5f826fc169e5f50aaecc20041112095b06ad82d6c2eb60e0b068585c2c15161f4b06d5832ac1b960d090738831c412e229950fc485be41a4237d4a56cc32242db60c3b121487b6c1476173b06c38219c194e1731295882f24172978d984a6897bab1b34f590b5f826fc169e50d9856298366180234ad15568e16c8cb269c0a7acc300450620e610bb0823841416090b058587c2c19160e0b068585c2c11160a8b0fa5821ac17360a4b06d58272c16b60aab064d8f0c45f0a6119202c825fc199e0b7f15568e16cd3820ac51a56919662e761f3b045d832eca9a21edb06ed85f6c107616db0f5d82eec130e16c70b9382e9c3f4e0ae7053d8299c3f0e6bd1046085b44b231405985628300419120d5d33cc85e04107a50b0b3ccc30041aba08d33b4c8350c1686174305ee830f4d382173b0f9d87b6c1bb616db04a385b1c148e0ac720cc826042da20a35042682e741219419986008230410ea267505ce82e32ed330c0106ae8234c695a2aad1c2d9a7042e761f3b045d832ec3db60ddb0bed820ec2db61ebb05dd85bec100e0c8704c38251c2d8e17270fd382b9c14f617fb0f838291c158e09a7053387e1c8a3208c11896904642dc61ee304f19d4641a1217710f7882c7cb8320c44ba8cc5ec410320904b28cc3a64f3d145198b689fda48431591986449d3a4c282099107068ba22c2330e4d300050466180208c1270c83744d7a14e19b5e8834e4dfa21f5104d28345412ca25dd15ea87fb453320e1d062e5086618020981380c5706611120c89068a8299411920cc9040e87e2410520cf10bd883422e03308890fb2825741aba08d305629d3a42dc61ee304f185f741ba60a352cf4834e4133279e9058f87bc41a120c7104b887e242df20ba5138d8df5416ba3c54bcf4c3194108959e984d18276413de4ae93b7482c7c108a0d1505328f7c465d21fc2bb74c7d943de20da50684824542f620a25070252ba63eca0b1905cc82c7c3de20da50f82834246eb60914ba74c30041aba7d691ac08be0c3f320b9906d085e84117a52d1126597ac2fed30c8904c883644e3820b310b9d87b6c177608c906148c48418e20d090bb887bc46a120d2ebeb4c2b145b155d6986008322411a6176d0fb685b3c11fe0aff045f83174144e0927069387b6c2fb6083b3f4082b142db61727067d832ec1b7e2d8b2d34c2cc42e6209a11e645c9a618020c89046990ea49d52176d0fb6823b418ee16cf05ef822fc18fe0c5d2c6093704f6126f0905138389c778a1edb06ed825342db60ac706df82be49e520921045a823043eea0a910baa8343287530c01045b8293c193e0e9f0bcf917849b8258c1057c93ca412420ac5148b8361c3f0e1edb041d85b6c197622c8a754c357411a64b29049e85d0c187a16bf04bf937048d627b09378496304778a094d0fdf82be412ba4f29049085bc4116a1f750baa82b5413ba6f290fc88374415421f190b775bca65fc26728a794c20041d020cc12d2859ca6d1920d31043a85cec3db60946a594d634415f258c120c49d4a43f6e0ccf05bf8277ce661752984008300412ba0d5d04698268c9b826d5123589ec241d0209210b78822d4fd020ac5378487dd42eaa0ad504ee85df495920b3d0b9e85b8c3dc609e3057b85f741ba60bd3043f8c4b4695a17310b9d87cec11760cbb0f6d8376c2fb6083b0b6d87aec2df6080706438251c2d8e0ba7071d85fec134e0a670fc38230410ea09532f6483744b3920d1504b28f7c43f8617e915a689e5ab3930c8905ca8a53450a21ff106ac8ddc41b920e20af64c268c13de0ea319e087c641cc60aa1046187e4446423df0a564c30041aba5e8904aa835543e7a16b70fee85b7c9e920d6f1b0887c64d1921f9105505a3261a62173b0f9d87b6c1bb616c7056385e34173a0d0ca7a4c3744ba92096535a487b6c2e76361106985ad2619120bbb0b63823243f1a1eb906dc9f582ba93404928a482e541b0e1f870f6d820ec3d760cbb0ff8834c457523e70a8a4c3224134644490f6d85cec198e0ea706989362457520d910fe182434173a178d0f638271c1b8e0ddb0bed820ec2f760dbb05bd823243fe20ea8a224c234c3d7616c704b387fc4575a3e710752838ca80930e993cc482e542e4a09a332c487b6c198e0ea726c487f0c121a) (ReplayFast.packedGroup 6 0x6d35864482f6c666a17db04248f7d28a6b096905669af54f7aa6f853c6c85b7c10fe0db70fa78367c3f7e0dbf04cf85e5c198a7a34a31acdab411a57a35857c8302c64ee3fdb073698614806a6ef90fb283514a86a081ea61ac2f6c19f65834aa1acd2b495b270350bed960d6114e2d8b17158be0ae06b0c89045d87eec779940358fb2839e42ede0aaf2bea8a874e68157d5845d8f7d44fc21730bdeac5b9cf1b20bb6b5eac300419121ff5383282514b8ca5a550ba087d0413620db105d88352416921777057b82be4ada949d5b8aa85f6c2f0e0b6721aa9fd542f060c1928049db56729e0ad8ab6ac7d9411a609d706a2834dc18165e5538aa85f6c2f0e0b6721aa9fd542f060c13060c940242e0e1f070f6d8376c190e0c673ab28254c15260b851cfa5fd561aba08bd0b9387c9c3db60ddb0b8382a1ce6aa0c4505ca82294468973558469834541cca25caa1aac234c2f32099304c182914190e1edb0fbd8219c2eb20953040987fe44551715586ae8221c1d0e08a7280494422bcab0d5d2e8085f6c1d0e08a7053388f2c6b024000ad2ad3154112e0a4f064f98952a4ab58c506ae5895618160af9148b8361ca98a1f86a62ac357411a65995049e834f41a860b430ba1830cc3eae0bdd061e8302c15f21f652a2287c3c1a8a091f06009a704f18248450b9d87cec1ada1edb06ed85b6c128e16c7052382b1c833209812180828d46a120b0caccac7d941aba08d3330a82cf42e7a16e30f718278c3fa616d70bee828f41ba60bd306058323c1a8a0b1f057c83004134656150736835b4d382173b0f9d822ec3db60ddb0bed85b6c17760c8704a385b1c174e1f0705238269cca320ea31e2587f0cc62a0981040c821d4140a0d151c22827444641631586008322411820a3505cc8211414ca08c904c88f7c28a2b080106009f8541182092105cc83a04148a0e7112ed5f85610020cc13a8c83a042de23ceaab0ace25c5085661586058322411a648150bb687db414ae16cf05ef83174144e0927069387b6c2fb6083b0b93833ec6b020af9340acc8ac15b14815aff287bdc181e0de7200ac2be4cf0a4844aff2c7d941a8a0af92ef29af94f28967e586008357412aa0d553d225af9618020c8906a082d0417c217e12d52834c2bbcb0c0106ae9fb941caa095506aa87cf41d2e0cb70f8f87e041c821fdd071e8ae142fdd7ee5860083574a2ca67850474833a42dd217810520820f42f1e0d6d07369a394eaca776504b38359c3db60ddb0fbd826ec2eb20bf1052982994108968e58643925943db60991055d87dec2e0e0b710bac8394c1209776584699d594e6ca08450549838cc114a264913f25cd9611a60d150732829941c660bf10409885143d757565852287e1418a60a53068a85d64729e0a04a4b2c321c8f0a0e86a8b2c3004191208d305f085f8410220d810420834c41ada0e6d0b9d87cec3db60ddb04a385b1c12ce0a4705639b492b8cb0ae10b7385f9c2e2e0c97062b82d5c19ae0c0b057c99e147fb57065860083224e94a76250ba087d0413620db105d88352416921777057b82e0418826da5054a8f00412ce1edb0b838ce2c186d6da5b9089169415f20ac52d5285cc28b4b1f6506b6839b413ae4185053c839e41c6e0ac506e8834c42e761edb0b939ea941a2a0d6533d85ea96a4124008ad52c5cec11760cbb0f6d85f6c1076172704b38299c1a4e3581134a5d29618020c8906a082d0417c217e10ff0820442e921f490fab85b5c15f24724af92c5cec19761edb041d8259c1a4e280ca392c34c42e761f3b0f6d8376c2d8e172704b385fec158e7925050b5b496ef0a1fed05ce838cc2f1a6125043a5e4961aba08d33f12838ccdc4a08bd3092c3a741146084cbf12c7fb41786170cb712c370c3fd20a38bb12c30043eca0d5d3e62829e41cf26c25072a825541aaa0c9f05ef828fc167e46e0b612d1094149e16cf06c79c3144759442586ae8234cb38a5dc506a182d0c2e861f43051982f742dde2fe10bd78a05c2fb60e470b9887cec1bb617fb0563828e42e1a0b0d0bf482fb414695dc586ae8234c8b8a16e304f1820cc81c145c5a9b09b7042e5d59c586448234c2eda1f6d0476823fc15fe08ef04d7836441aba0dd1069885cec3e761edb06ed85b1c2e4e0ac7042685c341946235cbe62dd3142d9e0bdf060590e12e98b0c0b3fa2553163db6083b0b6d832ec918958c5860c88c3415b148c5b8c283002e18b17db067d82be4158a2f44bfa2c322411a64b450be287f14149e0c9f06af8237c3fee418524a852d16fc8a6d4520c287c3c191e1ef7073696412da8b0af906ae995141a7a4844b2a2d21141c5e7945bb4095d841a4e083b065d9a112a28b0ca5041c5851610025a4504ae5f91618020d5d04aa83554147e0b3f060790614f48b61513122569161c9a352720d88cc9c4d8e08f4b122c3224ed027801046482744133a178cba22c2be49089544585138349c3db6083b065d99fe2d08b23090644521161912327f34e08c70c103a173b04ce8f442df0b348704a682e5aef0b0d5d3ca883432cf0b0e6d286c51e163db617db0b9d8311c198e0a271f30828d4a541438586008322411a6176d0fb68317415f20a27069387b6c107616db065d9c6161662390d0b9858616f1b20e0ea0c2df2142d8a1f370fc78313c2e3e1f1f0fcf8297c1cbe0b5f0baf82a7c1cda0af93f4090a16a1b2099ebe42d22141ad217d704278393c159e0bcf061782be4158a221f05475221612ba1f5328828337415ba0c4305218390c1aae097705bb85f3c12be0c3f0fbf82ffc157e0e6d073f994147a2a59050bdf94704129a2831190f8258aca0b690504a685efcb20b0af9286c5a41612c638a114189b542a20b52050b7385f9c2e2e0c97062b82d5c11ae0cd71a438265c129a0b97057c9a704158a25baa902d4fe43ec60cf7051787d7c1a7e0cff0bff82be4158a221f0fd75e01610024dc12ffc83a042de208b507568306cb5620a1aaffcc39c42daa0e2d146d8ec243fd567f9859885cc4152209910600882741911)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x701da1f683314bdda0af9143f85f6c11761fbb23f65dfb63eca0d4d0fd4986b28fdb0c01064482cc42e6209d10b688c6a2a7db17db0fdd991d287db16db061d87b6c14761f7b06a38329c198a0d5d3e2687bd413ea1eb5045e82df415f20ad8a0f6c28ec194e7c4caf76c32541d2a7e01323a5dbb61aba7c4d04fa87bd419b20bd521265abb6c5da0c0b04b482be489d962edbe7683a54d1017cedb67699804b6016ced84ca9a20299db2e7f05a95d3b63f3a0d950bce593b691da5b00a276c3314522e2361143f5a3b67b621708a476c3a54ce0170ed86ae85d1c114e3d0d3e2687fa47d921ef4a7b6c2d9c2fb6746cabb6c234c5f16746ca3b6cf00416ce176735b6c5f6c107608a71e869f1346455436d869082a62fadb4a750bed822ecca594d6da63682a7aeadb0a27049387b6c2fb6172704b38299c6c0d496d84ae82774150637bf058d505b619360a8b176d90542dcdb0af915a5539b619f20938bb36d04b4a059566d8b938229c194e1edb0bed828ec2e761fbb061d8c7d2c4db08010fb287ea46256203b0f84531b612d2444cba36c2f6c8859546d84009e1b41111446d85f48b57af0db1f890f88828a42d82702cb836c31b4e599506dbf568e5b4c359406dbad6821faff5b1f6506818b71412a60b1b064d8f05410ce0c67070582a2c1a8a1edb06ed87d2c19160b1f0b6d8321c3e0e4514bad6c322418160d5304338299c3db617db05dd8249cb5022440b0d6c889c59a255ccbf56c2c6c3e360c9b070585c2c15160e4b04e58322ca9595aad8fb287b9417ca081517c29ecb416b6175b0b8582a2c16160dcb2a56cb3444b7d64ad9f0e83002895b16db061d87b6c14761f7b06539bcb2a15b3bff3766582b63db6083b0b9382becd0296f2d86ae8ef2c5d5a0ad8ab96c2574137a16bd05fc5ecb65caa1f64ad96c23e41b5d6b2d8bbc9af02965b0d57046b8d21aa65b0af9060582b14ac297d2d84fa87bd419b20ad90bd0828841181652d86e88b6241661792d86059bd42b25b0e0b1cea5a4b6139a0ac52c265c4b6152a3c0119228d0aa825b08cd0644968b42fb61fbb049382d9c78020a5d12ff8e4aab45b0bdb0ba38229cf89a74811c95588b611121f650fa9823942f4a1fa50fc4881fc3da5642d94ed82b62885b0cfb04538f434f89a29daa416c26547675702d9f4d87d92a05b534d054a82654780217f30405830041aba17d135e68395412aa484d24a65af36dc02385aa5e6c7d9410ca0d1d059458f366ffe0adea1e6c2e44103a0ca504145b7361a261ed2a6e6c200411420a98aae6c7d4c444e7ecd07058392c173625bf0bb18372c44b616c316985fb362d96095b23a65bb3670fe4ecd8bc38249c72c20a5d06448234c6b7e3a1106798afd2e59b0801044482d34494e2d911e5d893ac674a0c3105448ce04159261451e7182c841d0208d119e58242ac19b175305a98304c10262344b7a6c32243f760927151d55d36114e0a671bc051d363ea625bf195d89312d69b09f5232687bd2e69b24d50bac54d362fa2484d32a682d3c15f2218b0bed833ec198a2f44b2a6c30041aba784d072a82554929b3bdb056f82be471d1614d84fa87bd49c9a0a2105be8adfa9c9b0c012d2687d642f4208c0a326c3004b89a0d5cad26c3574f89a09f50f7a87d64106a424d8701822f2f89b3a4b06ae571363d6a25aab626c7bc4abb14c4d942685c9417d20e9125a051136139a584cbc26c2b34dea1584d857c8e1fc6e01484d8fa987ffc18ea548d0fb182b4c15ae0cf7051787d7c1a7e0cff0bff827fc12d20af920c682514111e0c0b0fb2835141a3e6d8d8566950d29b1b16db05ed830ec3db617db051d8219c16ce0ca71ac0946362ea6372b05a950636e51a3b3b334657a362e123a5f064253a361cda088f3c02835facd1b0ac5044782b34b51b7c851fed5aa363d9a23aca546ceb1c3f5d728d8fb2839e43dde288f0fd75f23612ce0b670f6d85f6c3ef66340aa46c7d9412ba1f530fff923d418860a4307218250c2da60d570bab825dc16ee17cf04af830fc3efe0bff0bae87d742dfe09693306829e41cf20c15050a85f949c1a170f30868200414c60b9b0fcd8382c2e160a0b066585dac5275610d94188282c1c160b9b053193836149a094d29b085efacc1b4df51e8a82bbcf01a6c0d0b878a0c414160e0b060582e6c87ea0962b606c7d94102a25c905cd8382c14162bc2bc06c7d94bfea09450b87835141c3e0c0b06328c734175d5ff584008302c2e1e43f504b182e6c3f360e0b0b858282c2d960ccb0bb58f0c4527543f5852682534910a48450bdf537d63eca0d39317a85bcc3dca0815070a91bd4158a170f2b7a9fbd415f23fdabf7ac293412c60b9b0705895944c2956f5be4282934ab8146f58b878a0c471420af9056282934910a3fdab17ac972417360e0b061582cac2e1e39b12a7ac7d9419ca174506a285ce45f920a98a47ac7ffc8a6a1eff06ff8395c12ae0a77073b8273c10be0c5f0fef85dfc84ea0af9056287ffca2ea647505dd87eec3db617db0fbd8229ceaeb2f832b3a8b62acaeb086b06358382c2e160a0b0b658332c5fcd5175a0ba87ffc689541758fff82efca3c2094d11138a0c4161d567586d783574488e1fe90fcc822f2d4eb1fff1fc5529d617b60cfb04539f4d2c4eb77510fb2509d63eca1fff053c839e419de0daf0662961d2c8eb0c890534821a41191587586449bed414d2086917c382322c0eb0c010568826e467ea08c0b7dac3744198a0d5d2d5a87c54112a41b50b6d8276c3fb60c3b0f6d8376c10760a3b0b9d87dec2e0e0c0705838329c1c6251b5074c836643df25255045e546d617720bd905ac506d6180226ff172d8259c16ce08c10f6d85f6c13321f7b3c5a56ad618020c89385a8b96c64b6358b17c3823041d220999046482594b16a17db067d9e2d6114e7d68ac5ac281c16ce73351a035c2d6191216db04ed82f6c3db60ddb0bed85cec1b0e0c070fdd838c41d2208c904b294cd4669973358551831e2a66b0b95055185f6410f17d35866c88d5c15b1) (ReplayFast.packedGroup 6 0xac529e182eb416da0e6d05a787bdcbd860cceb011c25143eca1f93060594f0c1cda1ef706a285e3c15f217590fbd87b6c190e09673bb254f0e12d27ec2b1e1d370c18160ac504b482be496854dc385d682db4fb3a0b4eb2e1cea5472c145c3b701837daf38709692ce1c2be4d7ca6ac2a4e1d0d5418ce7f5506ed87c1ca0117ec3857c9ab0abd877dfd16e25bb0e3e621ee704b49e132ad8717db27408e5828d872d89380e5eb0e3ffe641d065f5ab0ec5864b430bca8253c44fd62c386b487e3c1c9e347f29015b30ec986784d05a782734a2a164c3863a9630c1b1e2fdaac61db80cc1861ef6a461c5f9cb8060e16a861c5f3cec0560c3856693b342fb60cfb04538299c18020d5d3736823a419d279830bac5ad0e10da5602a5a1c30041aba460331c18395412aa0c97065b830fc92860a4d276685f6c2e8e63cd04a69a10a92876e4328168303c18da0adf04668fffc9d996e43868182b349d9a17db0ba38299c15ea0b530ba982b7c1bc62dc5058d87c6c19360e0b0b8582a2c3e960d6b0ff58272c191648433421d9f942dbd48438faa9de0c13be0d930bf78303cbf070c6d14188f0c4dbf97783840085eb4181e28310bba822d41d020e7114e285bb412596383860083574f09a08e9067482b343dee698305a79cd34f3070d030636940b2d307084339a65260e154a0bc3061c5460e3eca095d0fa987ea4b55a7ead3bf69a20cb2062cd105058242c16160e0b068585c2c10d616eb05cd87d6c2e5609cb069582bac16b64d030b6c8cf04da06496cb441c25741c96094b05a585d2c1c160d0b044582a2c2d96092b04758256c3dd608db05358216c2db24d0319e0925b41ac61f7d0b618c532da071f7d27015340e3eca095d055e85af456aa622d048a5640e1862083113c08384412220c5118905040e3eca08152c605780e3f4a2c6cb701c34e4cff94e039c7a89f6aec075a0305775580ec3024150b301c299cdcd94603862787c7c5fb55a03852c9dff2d4072f1d2bfe5280e2e8e08a735a65480e10020a8137ee8353af8071f9337ee5700e14b255fcb601cc52c9cda17db0bfd833ec1bb60b590f9d82e1c1c6209b905ca5400e1002088920b685c2411e20af11b7353ff6175a7fbcbbfec3314cff957fd86e89b172cffb55fd29f69acb2f7fb1f6504ae87d4c11c60ce305718347c1a8a4e8cbefed05b418e231dab6fec7d941a8a4b9d20a8557f619121f650fff85f44d65a17db045d87eec1cf60d7b050385e1c124e0b67137f93df42dfe09ff072b829dc161e0c6d353a82e5418ca0965050f823241a8a0cc92a7e533f63eca0b4517f3553f6909a2dc5058d87c6c19360e0b0b8582a2c3e9609cb06458a904786228311fad53df6fb7a0d151cf393ef4c6fa0e9925be9363487794b7d85d6921341a066bbcb1bec20041112417d065882ac412ee1f770680824dcc2fa0bad24268b714e27a0b1b1ff88ce8ac2fb0acd2766505f65d7e0bad073692134887a095d0fa9981f4d8fa08e3067182b8c1afe4e8d0f78829d450620ead1b188242ad8fb0c8904699fef4a0fa0e310f68823241d4a0e33354682b346439507d906382ebac0fb0e1f068f9fef65b8a6e3d0638905b29f7b1f6506a2831b4909a0d0335de85c941a5d6bbd874c833643ef61edb0b6d90ef6530e5d9cbedec322411a60b9504d2831941aca096507198232412660c1d066487d945d7e0bad073692134c57a7d3d06a28345c1c3e0d1f049b8307c5b8a29c50bd8820a41d220d2eb15ec22243eca1f530f6b8279c121e0bf70b878223c5b8a171b0f8d8342c2e160a4b0fe5828ac1b560a1b056d8272c16b61f890f698be1413e20d13068e82dcc135a08b510aa88b6c3fca0e84be9ec20041112643d065882ac412ee1f770680824dce27a548d05d68bf6ae27b2dc50b8d8342c14560dab10aa8e38adc7b0bad0736921345b8a0b1b0f8d8326c82da31db070585c2c15160c1f0fa58272c19160e711e188a0c4452a1708b21ede0f4887b3ac7060b5e0f6728e4a8d05d78bafc175a3f5715ed92132807b095d05d787ebc13b96fdd840087d9412ba1fff06b482da42ed21f6905f387f9c1bae17d704278393c159e1ecf06e782f3c105e0c2f046e8302cb8ba0d0305629fb7414f20e7904c79a174151d7edd8fb2889942fa20969396e9ab742dee0d4505c799674151d6add9ecf9f374131d72dd8526825347fb667850ba75f3763eca1f5317ed82eb41cda16f704679c974baba0b8f06d28d0d43de21f050705836ac17561f4b0b758342c2e16170906758356c3e5609751c7a931743da60bf51fdf82b34a1b2174eaeaec2224191208d3261a85f6c3f760e7b05b3989741a2a0e650532838cc11920933066483074629a3af50fc48382c19e21f4b068485ec410520e9105475c9763eca16e51ea458976151e425d8b928a78488d95c5dba2e92172d8bb0acd0598531762e461738ba2ec7d9414f20e7904c782a3c158a685d84b48eb1a90bb096905628faec175a16f7113293e74df3b1ecd200a53e763eca174f39fc87d84159a5a8d2a1a83514171d4b9d8b84839c44529539d8ff48ff2c1871439d85d69f6762fa24534aecec7eec13f60a070bc38c2a4dd01659dbd4e85c9417d2429d05ca82994e33b0c89056c885343ef608fb046487b6c1bb60e910b7d85fec13b25144bd4ec361c2f0e1edb0bed85b6c2e4e0cfb321650a7618ca228cbe4ec322411a6172505f482e54aeda0c6505328276411920c39041c82724de3a09b306829f13474e61706b78ec322411a60be9041c830e4139209b3068285c1c3e0e1edb06ed85b6c11f6232cbe8ec2fa417220838b68ecb34412c2086105058c4841c160e510fc58392c3e222ebab88ec219c1cce1edb041d85c9c15f62f96b70ecde6c3f114e1d85f49db546715561d8435831ac1c16170b05058332c943b2cd131365c876983a0daea90ec21acf1026574a10ec7d943de20da51fe883422983b2d89110f5d0763eca1fa9240e590762fa2484d0fff9a072b03b1fff3aba5a07618da0b0ea40ec7d84e0d9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9f045f825a4a05a0acd3bf95002ee5c677f3052687b34d266173ebbf9c2eb4f7e60a5f3ece82a7af7e71f6538f9829e41cf20d793ef9921341d3e5df2bef9d213415bd5df3a42682d3c12d2484d05b7832bcb3e60cc52626567ce112a0a953e468f002e3e75db30f5b82b7c1d3e0b4f055f8265c448a17d104b482f34b5e60e6d0f9f56bce165a1f6506059cbe4128a0d450ff782be4a8695cf386448234c11920a6505ca822941c660d9d062e99e14143948f3864487d94d76650730b929cecc3fde0d452b0e82454e4e67873061483944b2e60e0b0fa58c4ac1a12090b0bd88342c429a1fcb102082324165243cd040e8387463c959738fa98282c125608ab04d58256c73aa63b319ed8b3442db216f918d0839c43da63f090b9685ccc1baa28dab939c7d943ea60c710692834243e960e0b0455826ac12b616f936e68c682f0e708890fc48e0042d963ff1250e541ce3eca1f5305a2825c4a43a09150684824941c4a1f4b07058256cc7661ed2b5d9c7bc43fde73b3a2368be24db6563b3844485b2c2f966e1caed9c5f4490996db3a23685f6c13f61ffb04ec85c9484ba0be93e8e9260c419171b38600832243ffe0d4105a082b8417c217e10ba487b9c3e2e09570bab82b5c2dae7cb305d690acc18ea7d9ca159c2db41b2d7cb3b259829e412d20acd29a882b14d7c964b3bc5982934f72578b3a45985e5c3d9a7b92a459da4cc4bde0c6d06f3582ce159a7b92a059c322411a668e30be287f14181662e2ab99c3a5c2d6e0c9f05ef82cfcd1c56b33ae9983a5c2d6e0a3f059f82b7cfa670b6d2e71574ced2661f310b9b821dcaa670d77047b914ce3d6e793385b682334f72569338644990cce06608d32319830cc14661f570b5f938ce16da0969056282be4fca546338644928cc3e92403306cb528ce84660aff045f988ce16da6ae2a119d294c175a0b6d074f82b1412d20af93aa9590ce3eca16f3040a8385419127fd33819c2d242eee603384db900ce16da6052bfe9def4c1b2e53d305d688914b55a0969056692212f7a70c8905b694f4c3e921f57302954f4ee8a66c5339d150f4e3ffe1eff06ff8255c1cee09cf062f87f7c2efe6752bce9c200411120c890fff9494c175a096d313a829fcf5026c4d056282be410860a1f3d4e930d42fb608bb0fdd827ec3ff60da70673991d4d4ea0b952bb68319414ca09d90464833243f120cf106848204c15820e8132f18248476520ccd0b9853d4e3ffe0cbf063695232cea77ac3063a82be4daa60c95323a82eec3f761edb0bed87dec114e581cb6a9c7ffc198a721cbaa9d054cefda484d05b68302c137e7153056694fe2e2a71f6506a29b6343fdd415392f788912fca70c0b2b915794e9ca66e5386058b85a9ca74a5312f782b34d4a60c0b0ffb821b446cd6a53a996886ea94a76ae33029826faa4a71fff0f7f837fc2efe4793065f5b14e11fe0aff35715d14e3ffe0c5f06af8237c97c5785386008322411761fbb1e9e5c14e11761fbb18fa5814e11a61fff23c9820cc2dae0af706ff8273412d2532ca3c9c3334b7257b93856293c4ab7270af90600832243ffe771305f085f843fc2174904ab8360410827893064a82a54162a49932f92824c2932709310b9d87cec11760cbb0f6d8376c2fb6083b0bbd85c9c12ce0a47067d85d1c1a4e0a5d3e268231413ea1ef506ae918d41b1a1eb5071a9f20418b20b7d0fac5e24ee1264d130bed822ec12617093849885cec11761edb0bed85c9cc0267a12a789c7e4ca1c577138fff9ec4c1cee0c5f23615ec4e18020c8923f18352417020c49328982edc198a09693e809344e19f6174704539dbb2ca271ff504b49384c152a3c0104b382d9c3db617db069d85cec2e6270ed0bc85384e198a5013210985f6c114e7a13be26835741c8e17471e86827d416fa0e34a109c234c167608bb04fd87fec184e396119df85cc4affa09d9101585ecc7fea1790a809d5b0cc0270d5d067d85d1c114e7c4d0f7a827d419b21fd5212651f8e97c677a3285682a54f5454be384278227cd5c553e384cc8f4eac7c70c01065283a4444ee3816b6f1c30ec83da44acbaf1c7eecd6da087ab2f1c234c17d27c9d0759830e2d3c71f650f7282f94102a2f853d968256c16b6175b070585c2c15161f8b0fa582c2c1b966922b571dcb8cc1c608beb971d0b8cc1c60e9eb171c25a492a142e38566825a4f2595ce38600835743ffe0e5504aa8327c17be1fdf04b492532d1c70c0b2c915238e1a9a506d28c15438e181679c2b071d1e8c90c6776304e69368c3fea5762bbb1d3e8caec70cc521b196d8c119a57a2adb1c233477fe65233b368340cc5466f4ca1b1c3004191208d30be282094184a0a4904b48273415f2287f0bed82cec11761ffb059885cc42da252630bc887f042f823ea906028376c2e0e08fb05a387b6c2e4e5a4ca931c357479ba16db061d87b6c14761f7b06a38329ca73a7c4d045e833641c061ef4a431c322411a6176d0fb6825a4139a75a335d187e729f4716cd32765de8e192a57a3874a8e1fcbb4547a38faf833fc198a4c6cb5d1c289c97473a733e265ce8e3eca0df3365158e8e82a20c7118725f68e2ef20aeeaed1c3654b5016da38605925429b476aed06cf5d68e139a0af93a768289c124e1edb0bed85b6cf94571a384b895cb2a347095d0fbe82c4c1d097ea3b31087b4abd47566d3e2683314fad976a39e188a0c4cd471f6506a29400af547337f37a685f6c2e8e08a73e269ad32c547337f0bed9280af9470c012c5183572d9471f650b79820545f0a0b5b0b8582c2ce14558a3867d85d1c114e614cb851c3574a646093d0562825a415f257230b5f9148c3e1d572386008210c139a3b010bed82f6c19f617473e9654c8eb2460969064782b1415f27d512291826faea470969154a9ab0aca470ac52ce15148e50620c6d2c605648e158a53c2b491c200411125aad1668830c41062546d05648ce0465fd4e238600835743ffe08e9067485ba4102e1fd7052785b3c139e1fcf071782904c7860d03301187e4c1816) (ReplayFast.packedGroup 6 0x94d0bba500ee3ea64bcd059487b4c3e26091d12e687f342f9a082d0bba8218c15654bdb840082224190208b1065883ac4196e5e1b16e28302c1636171b0f8d8382c1a16170b0fa587fac14360b5b0f6b9bb0c3ea60bad07368f3ac2f6e0a7504ba830b41d5a0cad0716825cc16662980b16dd14ccd9b61795212582b7ad9b7611b0681900cc19be72e305d68283c158a0a5904b487d94b6b616f3040a838545f0a6d4b073682be43e7e410336269dd2c3fdd5b5b8fb2825743ea61f930605839b41ada1f3f304d9d26c3fde1ef1163292a6c134a0d15262d83794786216cb0f658272c1b960e0b068585c2c15160eab0fad836ac1956175b28d1925b4157a71a30b7c832141a261ed3120f9be742e7d4c5b84fc9916cfada0b6eb22dc25741a72428b39399fa6ced16539b155587d2c11960ccb07058342c2e1608ab04d58206c18d616f928d1925b42d7a1ebd26a554e6e9b360e0b0b658f4ac1852419b06575366e3e9617ab0684839c4532a0921065782c94488e419b049985f6c5495419b85f49c672fd376b0b2b0e9238c2e7e7d4b070587d2c55560caf368e8293491e54a9b9cba9ca6e1b0e17870fc387b6c2fb6083b0b93833ec5f2d749ba24d8b19484ba0caea24dc5c541cca08d3318d930d42fb608131fc25826e3eca08d306a287fbc15f27a9d261a85f6c3f760c27049382d9c92364b1b8732838cc1026631b86ae9c47412a60b8504c9836142f0a0cd90fbd87b6c190e172711d49d59292370b950f9282b34b9e5611baf0d900cc19bd7e1b84b49abe2bc37561b3b0d5b86ed4967b6aa70dc31d4c0a5761b8be89a86aac370c010644825043e921fe723055a86e18020c890fb287ffcfcd616f306f9820541c2a2f8504ad82d6c2eb60e0b0b8582a2c3e960b0b06e594fac3e821f3105a485b9c2fae0e770bbb82bdcd7d60bad05b69213482156bebb9f591e4c136d73eba43592132a7d744eb063a9bf74909a0bad2a75825a4d3d655eb8469830cc14660b5706bb9b28ad3d741eb0b8b8325c18ae0cd73c26507ae11a656eb3d7587f4c106608f7365155bae196e0c9f05ef9c28af5d74aeb0b9b821dcdd854aeb86448234cb9d670a30bb687db48b555ceb86448234c2f8a1fc536d1553ae3ffe4f530587513ae3ffe4f6b0f7f837fc1cae0a770f678317c3fbe177f065f9e74c4ffd4f6b84b496dac1c9e0acf05e79edaea2960d4eadb5d75ac2e2e0c97062b82d5c19ae099705b69a4b2bad70d5d32b5824f41aee7bd30b5f595ae92d6596b05b69042ab2d753d3059f9842a92d71737043b823dc3d6e0b6d32a65f9ae10021fff2135822043e621737065b821dc14ee0d77047b914cc909a0bad06059bb0a84d70c01064487ffce0d61f4105a485f5c1cee17773019831d4fb3a486b86368275ae0d70d5d046987ffc8f56093d061982f3c3dfe602b063a940acfb3947ab86448234c3ffe5eab0bb687db4159e0bdf0bbf82bfc12d27eab063a9f674175a0c0b22d5c2174144e09270f6d85f6c2e4e0cfb053382b14dcd97eabbd85822fabd571f650fff9e4acd856094531558213c3d9e0c2f35258353c12d244ab0b7b58aae3eca6b2b04b4922ac2e2e0cd734558265c13ce44ab8fa28302c16da59c2b455d7194df0948abad959042c3f26584b05d695ccc191208d323959dcae2f8a1fc5046f9b68a8e570c0b29969e132b6570c7525255acae3ffe0dff062f87f7cf5861f650fff82c3c1a8a0a1f057c9192cae9675e330455e4ae149a4b2d3e1582514a45643d304b4827343d9a722b0fc99612c175a57333d158237c81657a2b8605928ac10fe53c2a515c2be4bca5722bb59985cfaa4571fff0f679a92cb8557c2b8fc9900aab85709cd06a75b0aea856084f05e79e0aaa857582b064f828fcf0571f9326e5560ae3f26402b3e25980aca0570c6d0f87580aeee1616bea015dd32cd59677cb06b485f9cc29577cb86448234c3ffe4dcb0be287f14109e089f064f8317c11be7c4b04b48302c175a4950a6e5c7ffca196096934e585e541c9e0b3f2e655a72e83960c2f049f9f12c175a532ca0e5c25748d961edd06059648c175a0b6d24428203a8d97514b29019dfccd1c56acb840087ffc11020c810b9b829dc11ee5ccbbe258302c99970bad2c915d32e3ffe0a4d25969632c159a0a76ac65d232c1ad2614aa465c2b343ffe50cb8f6785f7c3fbe7ac33e25831d4b4954f4ba1b682002ee97659d065755d2e3ffe7b4b04b4837faf6971fff25a5825a42efd4b4b8fff9982c12d20c5eb1a5c5cec97462f1cbea5c2224fa161f64b6a5c318cd3c54d4b8fb287d4c1b4a1ef11cea97a34122a0e7106899fa8ae297089f31195452e18ea4032b0a5c253c9c45414b84ae827742e360d0b051585cac15320cb8b325c26548ed9464b84ca93db44dfd5a4b85d69814ad4970c753e015292e1aba0b6d212582cf4c0a5424bbe99988caf8971fff2025831d4a096644b3ece839dac8971fff2c259f67414ed584bbd619e02c8a6a741d06475412e3ffe7d9d072b5012e3ffe478b0bf38325c18ae0e5705ab900cc132d478b8fff94e2c3e621737043b954cc14ed538b86ae8234c3ffe4e2320859162c167a17d30fe9900cc1bfd458b860087ffc2fa27a0b20c587d041cee177720195062e3ffe4e8b0fef828fcfa654e8bbb8599a2aed17095b362689aaacd171fff042182b14c0a60b6d062f82be4a91664753a4550a2e3eca0915210e821ac1ce2592cba45c7ffce439548b8fff82eec3f761edb0bed87dec114e3d0d2b3a83362c117746d0bed822ec8fda16db19fc92b62ee1708d30fff828cc9c661efebd85c7ffcc466177eb585c5b2c13960e0b0b8587d2c16164a1cbe85c7bc41b4a091539398ead4b2e5550b85b69838aca172be7064382a1c3db60ddb043387c9c1ace518cb085d738cd5c5410b8fff832fc15be16bf045f826dc137e400ab305dd78cc8e9460b8fab9c6caf4171fff063b82f7c2efe08ff057f9e02c909a6232be05c5c9417d23d0d0bed9e14c5f6a3334b205d59b4f89a7d6cbc05df6742d7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0fa58272c19165f82bccbc300419125e9705a082f842fc216d704b48302c4fcd5e97b34b8327c167e76978fc98302ca785669786448234c3f260c0b314b85f143f8a08df317158a5e12d26da73a915f25e3ffe175705bb8257c187e0bff0b7f82bbc98da67fd055f5a25e12ba1f530fff9085cf62e671706218290c1c8609430bab82ddc97cd6717af0d8340cb62d7b17847f9cc9ab62f0c01064487ffcca2e1f4104d8836c41762094906a4839dc2eee0af72f535945e3ffe69170f7f8302cc42d6917846987ffcc42e0995060587fcc17e60dff04ab8317c3fbe0e3304b382d9c2ece1edb0bed820ec3ef608a7340a5885e3f267c16a10bc5f3c9c457c178600832243ffe40e7052697f9c3e8209b106d882ec412920d4905a4839dc16ee1777057b9069abfcf095d0fa987ffc99ce73272ef38290c1c8609430bab92f9e12be0c3f05ff85d743eba7a070b7f5779e19121fff2f0d8340cb3ce174904ab85b5cf72559e78fff92b9c1bfe0c5f0fef9ec9c5b8a0d75058d87c6c19360e0b0b8582a2c3e9609cb06458f0c4f14d4ae786ae8234ccd8e16e30f71820ccba4e094d20365339e1aba08d30fff824f418660a330fab87bfcc056094d0fdf825a4e88940e786ae8234c3ffe77a7049e8310c18660a330fab85ddc3dfe55eb2f0d8340c9ace63679e188272c2e161f1b16e2980aa9acf770b0b5f8b71411061703064182c6c2e361f1b064d8382c1a16170b054583a2c3e96082b06b587fac3eb60b8b0fe5828ac14360d1b052d8272c16b60c8b141882b3412d20af91c4b82d4c90ce6b4304bf8364cbf06091ea433c7d9419ca09e505a283514123e0d9306369caec12fd77a7846987ffce64e4da7041985b5c15ee0dff14218219c3db60bbb102082be4db4f0acd2b0a5369e18020c890fff93a9c3e8209b106d882ec412920d49073b82ddc834f5e1b068197a9e9a4e6ea7b029826da9d4f1fff2d9385bfc12ae0c5f0fef9786c1a067b2716e282c6c3e360c9b070585c2c15161f4b04e58322c786228313c53c7ffc15f24f2735a1829fc814e5f83050f5029e1b260b530433982b41ccd4f278fb287ffc1a8a0a1f388e98332f64f1fff369356c9e191266c70ba4982cae64f1fff052b831dc2efe0aff33635749e949609beb693d814c197d4d278fb287e4c1106170306418b7141636171b0f8d8226c19360c0b05628382c1a16170b044582a2c1d161f4b0415835ac3fd61f5b05c58292c3f960a2b050d8346c14b609cb05ad85fac19162f8504eb8a0c4786263c705d6839b4ed464cfd0fdb834dcac060ce504f29caec149a0b4d04a6839343f46773b05db825a415f27c38b1e3c25a415f20acd0fb29271c1a8a0d373f239c5542fb6178705b39270ccb8549c7840082224d6860dcd0fdb9d5b41cba0ced0636987e4d1da4150b363c322411a654470bb687db418ae087705678377c17be1f7f067f9786cfd561f93044185c0c19062dc5058d85c6c3e360c9b060582b141c160d0b0b8582a2c1d161f4b0415835ac3fd61f5b05c587f2c14560a1b068d8296c13960b5b06458be14b88e0d0f14188f0c4f48e414705138249c3db617db0b93833eccc05414784b482172fc8f0d5d05138249c3db617db0b938299c99da574cbd23c7d94175a0e6d3b51933f418fe5603067282794e5755c478526825341b7e096921c25511e1002584705408393cdc35584784ae87d4cd50e16dd04718338c15c608d70fbb87d7c1a7e550b0f5f8302c111e0ac5056685f4412d20af917ed82eb41cda0d6d2426835fc1a0641873dfe9ea748b0f4c350bed87eec184e092705b3973cce2763728a0c3ca0c414ea097505058242c1c160d0b0ff58286c1c5a0c0907565aa1e10020889248387c042dc21ee104f0837842e2e0c9706ab82404bc3658873c998265ab10f1f65063a85c0c5b8a0c83058d85c6c3e360c0b07058342c2e160ac50b75828ac2e560b5b04b482be491865d070fd18b1b465e21f38ae83c7d943ea60acd200a82e5c3eaa0a0d1fdf8368cbc061ed2a483c25743ea67cfb056e8290c1c86094304bb8257c187e175d0fae85c3cf40f6a072a8582afad40f0c750fc98302c2fa20969260382934129a40150bdf5301e14b20ac52c9190bec15f20bad0736998341cfe0d0325fd8a0c4cff60d6305cd9b5441c160c2b0595953d2cff71f65040a9f7f4807a0acd110f52fee3eca0a0b048582c2c19160e0b068585c2c15161f4b05cd828ac2e5609cb064d88d94a9ea3c310f729ea042e724f4b058c83364160a1ef10fbd823ec1a121edb06ed85ec4120e1f070f7c8ce2c807942fbbed19430af9f70c8904699b5ec2f8a1fc50b9b8227c193e5e1b068187fdcbaf62dc5058d87c6c19360ac506058382c2e160a8b0fa58272c19163c311418825a4db460af905d682e54cd467a9d05f7575eee2960e9eb6bdd8b6c18ea4bdb28bd87e4c158a0c0b2665825a415f20acd1bc1545ee82f617953f0d505ee18021f6506ae9786c3f260d0316e28320c11061703058d85c6c3e360c9b07058342c2e160a8b074587d2c10560d6b0ff587d6c17160a4b0fe5828ac2e560a1b068d8296c13960d2b05ad8322c78622f8514189baec1caa095506aa87f7418160ac50be8825a4b2460af905d6839b4cd464cfd04ef85fbcac060ce504f29caec149a1fa304a6839342dbe773b31dc835badd770c0b235d831b410022531044451aee3eca09450672827941a8a473ab95dc2004111268bb1e7592cec1ce20c71044c83a043f1208b50bba82a843f9a3c64b45dc2004141216f114e283a041bd216d505e085dd43e5a317ebb9dd2cec2de20cf1359d51cee2fa20c6d05e69d4ead677175120a552cee100208891e75839c418e20e810fc483544116a403aba9dc25a4b2460af907369b80ca2760c1f32ce83abae2774b1b0469544ee159a423b050485bc419e24dcd14e2833248c7616d91644518ee18de7a9d261a85f6c3f760c27049382d9cb9e5423b84008222479d60e71063883a043f1208b5201d835441a520cad286c87f342ede) (ReplayFast.packedGroup 6 0x8010fb287ffcf1de0a8106b487f9c2fae1f8f04278393c159e1ecf05e7830bcd4960d4f3363829e41cf2098f2915825a4bd4578ef8400822243eca1fff21b7832043e620b890f7382f5c2e6e0cb7043b829dc1aee08f73363829e41cf20979051b9743c80661eb6a1b7c22243ea61fff28d785b14138a0dc5058b87c5c3e6e0c4f0b8f87c7c3f3e085f052f8397c16be175f34d782a7c3f260c0b2cd78340c5b8a0ac5058d85c6c19360e0b068582a2c3e960d6b06d58322c12d25923057c82eb41cda0d6d05cf85fdc506255af2fd782934129a4284afd7c2b341002729b22c3837bc3de21f051e75839c41d021719045a829bc2eea6b2d0faa85f6c133e08bb130382cbaab5f1f6506a2837bccb3a0b2eacd7d0e74b24569af863a82db4158a4d6ca8d7da6dc175a4eaf0bf38253c145e4216a757c300419121f650fff938bc12820b41057085d243e920a9704ab85d5c3eae0ad70b6b9c6cc16da0d972e5b87e4c1106170316e282c6c2e361f1b064d839b41c160d0b0b8582a2c1bce0857074587d2c10560d6b0ff587d6c17161fcb05158286c1a360a5b04e582d6c19167dfd1e189da8c5f0a2831067282794168a72bb0526825342f2e0af904b4945929c5f0c01064487ffcd39e1f4104d8836c417620d4905a485b9c156e0e7705bb85ddc19ee0af73ee7825a43eca4bcf053c839e41c6e0c3704e69c4b4198a342b0bed822ec2f0e0b3119c585c9417d21f0705ca8376c13722a76a5e7d786c1a060af9066293874186d7dcf84db839b413ae1fb73ece87d941a064d2716e285f94fbf969cf8fb287ffca99e0c5706ef82f7c2efe1f7f047f833fc15fe7327053c839e41af217e50477826bc12d20cc53a67822fca91a0c0b1ddf93ff41a1d74cf84e69183aa99f1f650fff96d3c2f2a0c970fef830fc147e0d3f059f99b1c1af217e505b682b7ca91a2dc507368303cfbfa09deada7c7d9412ba1fff3bbb9653c2dba1f630faf827fccd8e0a79073c825e43dde5d0f05b687afab29f1fff2c4785bfc1bfe0e57062f85f7c3ffe0a592327832fc198a5b2d25a59d22a8c9f1f650fff831d43f260ac5057c9b80c19de0e792f0d8340c1106170316e282c6c2e361f1b064d8382c1a16170b054583a2c3e96082b06b587fac3eb60b8b0fe5828ac2e560a1b068d8296c13960d2b05ad8322c5f0a658f323a82c3c3f7676a30bed930d4143d658f864487ffca51e0a7f05879da8c143e0d93261a9ea742fb6711d0fdd82d9c4dfe0953389d82e543e4a08050bfc823241be249d4a947c7d942db227ff1e189da8c506263a32a7a933f419ca09e50fd19caeab11f1f652b878227c127e66c7053c839e412de1f2f04b483314905a4c4cab87c7d94ea1e1717066b99b1c14f20e7904bc8385c182e096936879743e18ea77fcb687c265c7312660eba87c32243eca08d3210785f143f8a095f046f99b1c14f20e7906bc839bc2e5e09692d0783a7c139a660f86629183ec6966de314865683e18ea453506818302c158a729b05ca5083e3eca66f7063a8302c1cda700f064785c3ccd8e5cb7053c839e4158a45c2b807c7d9412ba1f53052c82b14d7ee0a4307218250c17fe175d0fae90bec1cf27a06b5fbc7d94d3ee75f720bd9e02c14f20e7916e29b80cfbfa1f6ebafbc7d9416fe7dfd16e29786c1af24534b4fbc7d941aba08d30bf287f94cd8e5e1b0b7187b8c13c60b7f15b29feb2cdef5af7336382db4137d5af78fb2829e41cf270f704b4827341aba08d33c7b85b8c13c6086f04f79b4d4b9027052bc7bc3314c816092f33259f02ae1ef0abf04df82dbc195e780b04b48340c198a6a02bbbbc357411a61fff06218350c16861f43051982d5c107e17ff0f7f85f4412d21f650f87919dc14f20e790b7785ebc502e17db05ed939dc2d7e09cd148687cec1bb617fb1006539de18ea4535068182b14836d46778fb29786cb36e1f932e5b8220c2e062dc531b382c6c2e361f1b064d839b415f20e0b068585c2c1516097f074587d2c10560d6b0ff587d6c17160a4b0fe5828ac14360d1b052d8272c16b60c8b3efe9da8c5f0a2831067282794168a091f395d829343f460e4d3b9d8cf342ddd59b785b685afad36f43372f5b820fc2ffe74370f87506de502e17db325657adead6e0ddf067f9d0dc1a1d56b7ad5b8253c145e74370f7b56adea56e0ab7067b9d0dc13ad52b78fff932dc13fe17df365b572dea86e1f64b65bdd0dc4ffd4cb784b4912dc15ae6e3706f3512de14b20af9305b8327c1a7e0b3f0fc99a38ac16f7737044f838fc127e482d0fc99648aee6f0c8904699dcac198a4b370fb19b8dc191d4b378fb299b1c1cf2482d366150cde10021f650fff87c0415c216e70bf385c5c192e0c57072b82d5c19ae66c7053c839e41c2e4e1b2d018265adc6f1f650fff9d0dc2f2a0a97055b8253c113e0ddf0bef820fc127e4907073c825a4198a482d0fc99d48ae86f0cc5221b550de12f20c832f0d510de3eca1fff344b829e41cf2097906bc99f5c102e1fd7052785b3c139e1fcf07179da5acfaf0d5d046987ffcc4ae093d06218350c16861f430619828cc3eae17770f7f85bbc2f5e281704b485f6c17b60cfb32568340c99ae16bf04e689db4521a173b0f9d87b6c1bb60bbb040385fecc5ae1f15044a85ee41ab20c38b16bdbd5c55da087906528b40457c14cd78644831d491ea086d0605825fcdeae71572eab87b6c4eda0a5d157682eec153a2dbeb7abc32241a2a0965303a9195c3db6173b05fd98f8c187208c906ac85eec7c860ddb06035755e191271570f6d82eec100e08790bdc828c43da20d5916df9b00ae2af0c010b9d82fec1b0e0b953b2b828e4a7c60b58bb2bc30042fd21fd91c0b5195e19120bbb0403823247c860e9106ac9b00ac4af1fff362b85dfc12d26e52b62bc7ffcf92e505706ff8255c1cee0c5f0fef833bca4a60c7533fe5415e18020c893ccb87d041b620bb106a482bdc1c6e6ea7063a8302c972e0c6d247a52e5e1a062dc5328582c6c3e360c9b069b8382c2e16)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 124)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 136, 145, 152, 169, 181, 193, 207, 249] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 249).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h85, h90, h113, h136, h145, h152, h169, h181, h193, h207, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b68 b72 b76 b84 b90 b96 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x23307ff41ffa07fc1bfd0066c3e9817fa0f4d03a60da6e0b4c03fd01a68753035340a9b0ca60efe8253402983c9bc34981bfa0a4d02fe0126871360c4c044d0cfe8213001370fc607c681e343718171b01c604fe807f43b181b1be058c198d04c6806307a343dfb0746034686a341518051b8723032341dfa048c088d81bf06bf4011a1f0c0f0de070c1b0d058680c3074341a1b02860c868243402183c1b838301834341a0a0c020d87030303415fa040c080df800307fd41fea02fc1bf505fac07e839fa1df506fa067ee05f419f504fa807d07bd60ef41af5057a80bd073d7833d013d431ea04fc08f5007ac3ee81eea07750dba05bae03741d7506ba815d065d6097401750f3a863f023f7c1ce80cea1a75053a013a871d60c740475043a801d07ed707da03da86ed417683b6b06da02da866d41368036bc3d681d6a06b50d5a055a80ad61cb40cb5007e812d062d7045a005a87cd41e680e6b0d9a059a80cd43a681a6bf814d064d4126a01341e35071ac3ef81efa06350d1a051ae02341c35061a810d020d4006b0fea07ea81f5437a817abc07a83baa0dd502ea0cea8275601d4077d0f6a83b501b570d6a056a80b5439a819ab026a0c6a8235401a83eabe0f5407550daa86df02df416ab01aa0eaa835540aa832ab8255005543caa0e54065586950295404aa1c540c55e045408550fca83e500df40f2b0dca05ca80e543af83b2b836501654332a0994019587a503a540d2a1a940a95f80a5072541afa0c940495044ac0af8012a1f15078a038ae1b14197d028a825f005f61e7c1915048a8045078578385039f40cfa1a140a15010ac3828182a0415040a000ae1fe40fe503f286f9069f60a7c027d0e3e831f011f7c10f817ca007d02f20cf287ef609e401e50f7283ef01b970d72057281ef405c839cb067202728639411c801cbc3ec81eca1bbd05de0db282d9603641d6506b281590259700b207328199434c814cb01320e328319408c800cbfc07783f4a0fa503d20dd282e960da41dbd0cd2836f0269700d20f5283a940d48354a0aa580a903294094a08a400a5e1f240f25039286c900c943a4b06920292864941248024b8789038940c4a05bc19bd868902894044a1c240c25f04de0212820940048037a1ebd87f103af40d7a1abc0fc5c0f88378a0abd05e201e2c3b88057a0dc50e5e065ef02e2025e862f41178038a1ec583b101b14358a0ac402c5c0178398a1f3d06620262c1e78318a08c500620fa2fc1e880e7a1b3d059e019e81d161b440b4501a28351015170ca204a2805143a783c8b0722069e8191434880a7bc1488327a02450e22049e8311604440845009e878f001170fc207c2838f40f08370b05c201c2818f43b081b0be1a3c0a3d02c2866102614047b00c20e1e87a141d08187b81a106a14087a0a8402858721020f4190a04840885e0084003d0fee83f707c140e0b058203ee80c143a081a0b814106f7417ba19041e05818106814140a02041c05fc1808080a080500020ffc81fe60bf81df906fc817e067e704fc00fc87be435f007ba0af9877700be439f20cf804f9e18f808f9007c81de02de406f30ebc06bc815e432f012f3805e079e41bba0e780679869e009e40bba0c780479f043c003c87ee433b81f7209dd807707b741dba06dc07b9c377003721add056e016ec39b819ba04dd0c6e005cf0f9c079c8237401b83eba0f5d81d706d740e720b5c035dc36703aba0d3906ae02aec32b812ba053900ae0c9cfc12703cba01390f1c072e838e606381a39051c808e070e7061c021c820e400701fb30dec05ec877641bb00bb3c33b00cba09d900ec0f6c83b6606d81ad9056c80b607367066c026c8636411b001b30d2e0fac83d640eb036b3e0b5803590eac83560156432b304ac00ac879641cb014bb86960716404ba1c5c0c5d87e603e6408ba07981b99e0b981d9902cc82170266403330f4c074c801740d30353382a600a6439320c980499802603c640e321b180b19ff018c0e8c834643f380a320f9d81e706464373a09181e19c1c300c321a190e0c060c810660b9c0819000c87fa03fa781fa06fa417d21de80de902f4c073833d209e900f40ecee0d9c1ee902ce8667026760ee806e90d7482ba00ba7c39d019d204e90c740474806761e9c00e90fb483da01da70db405b480da43ad01d3b06b402b4865a412d00d3bc02d03cd20e6903340d3486a760a6802690e34811a001a70fd407d481ea43750153b014e0e4e8327409380b53f0cd4044e8027413503e3a01a987aa03aa41e3a06a8071dc3638163a1aa905540154c39501952031d0e8e0254f068e00548147432383e52091d804703ca40e521b280b29c3c381c3a061d0d0e0194c3a500a52192904940094f8287078a41c5206281a290514c0450043a1c2906140214e1c1c0829060e800a07f260fc807c90de482f20107780f2077241b92081c001d0ff6c0b901fda07ed0ce404e4e01c81ec9076481b206b261bec0bed01f680b207327f06640ef6837b40990319208c9803207d241e9205ec0749c169006921d4902a400a4867b609ec0e4903248692007b782920092438920c4804490424c00903dda1f8907c403c4e1b880b8901c4876203626058809890776806207a27c1d100dda1aed03440d4482a2602881c8906448122022270044078481c243610161301840e84834240a103213c121002121e090704030482bb61a0802ed0e768282033b701040e04830240810101300040ff883fc40fe037e3f01f80276877c41be00be219f1827c007c43de20ef006f1c35e015e202f10e780678c31d809e218f104780476f00780fb883dc40ee036e20b7180dc075c41ae205701971c12e002e21e7107380338c34e014e202710e380638f811c021c43f620fb000ed03d8c3ed81eda076d01d80db6e1db00db102d8866c026c601b00b6d01b686ac02ac780ac072c4196204b018b10eb6c1ad8116200b107980398e1b30056d0698865b025b6016c1e6d0736819b014c7f864c024c434da01301e310718c0c60346202310e180618e043008310536800c07f441fa303e80de880f441ba004dbc0ba033a209d100e80f6883b461c6c0c6d036886b402b4701680e688334409a008db00680fa883d440ea036a3e0b5003510ea881540654412a300a80f28839440ca034a382940094438a20c500451821b0214400a21f900f91e006c07910fd683eb01eb4375b05d601d686e441b200b2386640264403221e901dad836b01a440b5a19ac0a91f80a4072441922049008910048c3e201e2207110d880588e03101d110688814406446091009ad0088878403847818406844035a02101ead0e08c18201d5a041104080356e1aac00110ff083f801f861be00aad05f080f807787c05581bc21cad065602568178618ac19e104f0822b007870f70077081b8405c039c3067002708638411c03ec3c01581ec21f2d079603b086d860b6003610eb08358015870cb004b081cb436583cc3073003308698414c0165bf809800cb43a5a0d2c052d0c96c38c018c2046104300030e1fa00fa103d086e8024b4025b0f160716818b407403b43c1b400b4219a104d000d087a860ea006a10d5082a800a870e50065081284114001430f900d1683c8436401643e03200a2d0116870b030b43a4302900c908248402403c438388018841442042c082d830801084104200201fc1e0fc007c105e080f0077041b8302e00ce0827041d800d8386b002b0439820cc004c186300230401821f400f41f81d006d04005a0b401fcd01a0c1f983a820d4102a003e6e19401bcd04a08050079060bcc0e410320869002907809000f3438820c401dcd0420c00803f020f8103c006e6e1b8005cd0ce682e0076060d80058104e6866002607c0300039a1e810740034087b361a800ecd036682a006b3701400e4082b34190011030040078082c0406003a03c1a000a02190104800080878060e0006010d0080b30733705000100870041998099b06000c668100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb90f2d898a63be6162a9d14c7a4c5b112a29861e8572c1056162b054d8776c3b7a0c1317208268c1326165910204bf262b46174d047149f2610021e89061e8b2246de20a890b4489e243be61e6b054d8776c3b7a34c90b6d87b6c13b617f304058282c14760c6b04758b12269930801061e87d4c16a61753057e827f418261fd304d187a4c16c60d5b040587dac3eea0b750ba6826843d692949861e87d4c3c960d4b0ba5877cc10161e0b0f2d82b6c3d36083b17b84b1264c121649047885dc43b020bc11024c7dd416ea174d0f5a4de263c261dbc93c4c200470122b898bb88ce2610e21d8091c4c32a442213d8984d082dd25b130a130fe94d6266a1216a310c44e6263b020bc105ba4c6262e9a0a8c90c4c7d4c3f160c4b0b25877cc10161e0b0eed8356c2bb62b089644c7a2415ca0d690f348592251131f530f2585d2c3be61e0b0f2d82b6c10762b0985b18cc2616a617530b498b42611661fd29a84c30f43f1627d1061e8592c46e21e0b057e8576c2ea526098f4482b943ea615c90ee48345414ca1fd306098dc4270130801061e87e2c16d60adb05a985d4c73e2080b06b587a6c3b7a09fd0fba82dd42e9a3eb09cf8c7a2415ca0d4b0b24835a45de317b10b444dbc610020b610b708760255e30c3d0fa9857cc3fe6160b0ef98202c3c161e5b056d85f6c2b362f718ba9876f44ee30afd06098adc616c6337184d187f4a46e30c3d0fa987e2c1896164b0ef98202c3c160a9b0eed8356c2bb61dbd05b185d4c13462271860987f4a78e31e890572830f43f160adb054485d4c1ad21e130b24876f41a96080b0f4d4aec61a2a0c4b0405831aa7b630a3d1fd082e8c5ba125b18ef98202c15361ddb06ad8da827d6309a11758c29b43d6936b1851e8300c49613ab18400859843ec21d809158c292c79630a0b04754b2c63b7a34b18f0985d4a4963160304394e2c61802086304a687dcc10c20ced053a4dcc63bb216790f1c828e256630a3f0aeb82ffc105e165f0aff85bdc586208ee9498c284c2b653131851e820e42b061dd89718c5ec42c91363186358202c3db53a3185668b0c2546308d30ace85ecc3e193c31854d876f2586329c114108988470631e8b0ac5877cc3c160a9b0eed85d6c6d4127d18ede8ef463be60a9a95e8c2d8c67a337910f6d48f462b261dbc9ee8c284c2ea52dd185c187dca6ba3088904058312a73a316d50ede4a74615ca176904f082b3410612ed18bfb82e4c121d26d1860e8778416a609d90fe58282c13b52cd1946885b6a69a31df3056d4934615b61df30b554a3462fe6161a9868c348c10e520d1853d89c443d76159d0553820f276a30ba90b184ad46107a159d1dc848d4611a61d7b047d85cec2b7617870f9385b9c10aa083d0fee856745821265184c4831a4682208550ace8291c107a15bb0b53491462eea385186ad8202c3ed530518ede8208c19c53f9184ec859625f2316d106984de4610160d5a93c8cfe0415913b91846e85cca5723175f05c882cba472317bf05c8876ba5b230989046985dec108e0ca706738cf8415921fdd063482b7410aa1fb30b994ca463d5e0b910adf4f2462b221d910f974d24613120b310fdd829ec2e761ebb0ebd82a9c77c137118fe1856ca4e230989046987eec14f6173b0f5d875ec3ece0aa7056485ccc15ba1fdc9088c30e417713e118600828f41aaa17550baf87674107a226106864f04611761ec69608c5dcc2e65341184c48234c15ba0c690b99821543ece173b0bc34df861576084693f0c2b742e653be18564821a43fb933e186538339c7bc32c01041e4b786147a08d304e182f0c3d5e0b6f0ff7825641a320aa504b2832e43cf216071170c5cec1a0d3ce1843482b2259c30abb0b434d38613120c7b0bbd8cc04126130e185428321c2d0e173b055d8201c120e2b618b1c82ce266c31dd911b0c2aec17f53d61840087a2415ca1d810b2485a8412d2083090b0c20042b4209a10ec24d9862cb215b89330c2b942f4a0cc50bc24c98619aa0c0c9130cdc843d8d3c618bf9878ac2b71346185be858e411720a03059c4c1863d36080b0bed4fe8611ba0ba304a64de863ea608d304518268c129a1fd3046e87ccc2e6535a1861e87d4c3c9629c10ef982b0c2d8632809750c29942b7136a1912089c824d430c3d0ede87ad46882169a9150c239414d13ca184008d0043d1134a1840587fca4943080104b08a102514309f504064c28617ea1ef49050c32e47e4308bb0f034bc863d321ed89b90c22ec114d2721861e87d4c5a4216c31f108e9043fa52d218572830f43ea61763047182b0c42430af30fe94f886187a1f530b618c3024c4308010f4482b945b821d8106288258410622d4105b48592250430ae5061e87d4c2be61ff30b05877cc10161e0b0f2d85f6c2b362cc096e0c7a2419c2394116a08592253830ae5061e87d4c3c960d4b0ba5877cc10161e0b0f2d87a6c10762cc1912087f4c15e63a4104718c3062d461dbc9060c58e411713f41866e82b225e830cdd1ba0c76741591274184c4823a415d20ac899a0c75ec159123418f448f9043ea52d418572825a42ca208309ca0c2b9416d2171106184850658021fdc9f20c2f4c2c912e418f4487d4c18921fd29d20c2b9415e61fc306714890615ca0cf304d18238a688317f304b54910619c209d50fba4a10619c21d809820c77cc12352041861c856e27f03173b0ebd4be063b7a37818ec08566c3c16160a95c0c77cc15b60b5291c0c208c3fe93d818ba187f625b030ce716008960618f6177b06538c60616620d311f40c26243fba083d04348ea0612520ac89540c5cec167532818f2d85d8a450308030eec4f20615ca1ec505a18276249030ae50f92823141a293081857287de413713f018572829946e0309a30bdc49c062eb217409d80c5dec56030d311980c5b4415912301860082624147a1f19044c82df43d4e15a70ed385cec157615bb0fdd85dec13760d311100c2b243ea217409600c900411a5340194008760248031ef304f985cca50031ff304058352c2c91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f670ef387b1c188e2c01042a8269454620ac90b9982b743ee537758f4487d4c2b920ab319bac5814194923758572857943cd22c8904a585fcc15161e2b05a88c2027ceb1f53173ac776c5b1136759840832a416a13a758f448262415ca1f53046982b6c3db61df304058322c3c96162b0eed831ac1ab62c8917e4857e4586a09a30fe987ccc7a6a0ba5063285e942c921d8f0b6485a3c17220b311a7087eec1576173b05a3875ec3df615c70fb38779c15922c010b9982b742da20a6905f88f6c46f421ff1053a4f4d615ca3081068a87e44164a0d310b4787eec10f60b91068c890624c6b1e890572831942dca16490ee4856ca586b1e890edc856e43d520b50941ac20043d121fff15628ed5418220a110b8b8355c15ae3ed90b5185ba473aa15f9166a4e756187a1f5305a985d4c110616930edc858ac3c561df30bf98a09417b62d08966ac7b6c10160d5b05b185f0c1a2e0b91059882a941a3220a1043d4ed5610021e8905728e45416c23b1510a28e2546de21f31045885e24126e35890b51822242bca3055056d87b6c3be6080b0645820ac2c560d5b10b44c156187a1fff05a985d4c2b2608830b4987c0c5d2a1df30645858ac19d609eb044d85ee43dea095d18c482d425d2b1f530f2d8a0945f9208b30fe982f6c2fe60a8b0f1582d442f7138958fa9857cc3fe61df3040582b6c504a17db19844ec56187a1f530b7187ddc2ea636f1056d877cc2be53915861e87d4c5bca3a1510a285b8c3eee3fe50ba94e85610021e89061e87cf4702a1f31049b890566b120c889c0ac30f467ca0d0305a98ff9615b615db0ef98782c3c96164b1ef24cf96511221891ef2cb22415112de5840087a24187a08b11532885146d4a28e50ef987e2c16d60adb05a985d4c1a061f03144482dd45912172d0b444a3963ea615f30f258776c2c762c891292886242d1233090f4482b943ea61edb0405831ac2f621649055485aa41a2a1eb30fe985a4c3ae52a658400830f43ea616e30f9e85dbc2ea60adb0f6d8276c2bb61df304058282c3c1615f30f25879ac1ab608eb0b258b2245f9216890bd888d0411e217710f5a8e6226d4b1e89057287d4c428a37c51412877cc2be61e4b16448949416c6218906ad82d6c2d12080b050587b6c14d617b10ba985924156635258554834524a4b08010f44830f416060d0305a98276c2bb60a0b0f05823ac2c960b750b4482f04684b17b10ec085dc42c912825861e8796c15b60b6317e2c340c16a537c5861e87d4c738a0b6306818328c16a62dc58fe982b6c4b8b1df30eed4e7163ea61e5b06ad877cc10161ddb0f6d87f4c2d260b529562c7a24187a1f53056185b0c3d8617570abb835bc16c61e5b06ad877cc101615f30f25858ac189636f1164482a242d1217b10b2482aa4628b0ca905dc485163ea63ed90b8b824dc50722d050ba982b6c3db609db0aed877cc10160a0b0f05857cc3c961e6b062d8776c18d60d5b04758592c6de22c89054485a247d0a28850fe98768c2e9a3a409f42c20043d120c3d05b18238c2dfa174d05ba826843d6a34858ec0823c4710b1db10b244a21610021e89057287d4c3d461573068a857242c9217710ec082f0452712d058400830f43ea60c13057e827f42bfa091317fc8dbc463f239f90ec08268416ea0b6b0fb5823ac3be6080b05058776c1ab609db16fc4bfe63ea615f30ff9877cc10161e5b056d85f6c5bf30b631afcc2d4c14e61fd29cfcc20041402357898fcc7d4c61f21df30f258776c59121fd305448312c2c96080b0f058356c2bb60b63053982d4a61f31f530fc58796c15b60a8905b182d4c59120a730ba58f5e63fa61e0b041d4d5e63ea636b913dc889e43be60b6b0f2d82b6c3eea0b7505b182d4c2e9a2338913cc7a2415ca1e4b0f358b2242c920aa904788345418d6080b0fb5881224f730ae50fa9835a43b6216890fc58312c3be6080b0eed831ac1ab61fd3068a855cc16c536b98f4482b943fca38b90ae482f242d121fc1042585fcc121538b98fa98d0e416c60ce30ba68a4e43be60b6b056d82dd416a623398536829cc3d6a1fd304b585fcc17b529398f4487d4c3c961e6b062d859243b4608f1053987ad416a60b751e588276a6873095b121cc5fcc17560ca4941cc20043d120c3d0ede82a6c3d36159b0ef98202c3c161f8b06a58582c591236f11cecc2a242d1231d98bd88ae242c913ed98fff8a5246b122af1116c8355c3cee27c8916cc20043d120c3d0fa985ba443523ee9064087f8418220a110b0b85a5c3eae1601058087e2453d21fd310ac876f4153629598ef98c56615b63dd090acc2b943ffe28a90fe185d4c15b616db0f6d8276c3be617f304058282c1a561e6b0ff58246c11360a9b04e5832ac2c361d9b051d831ac1ab61fcb047589c845f920d5d128c8d2643bc2157506848242417fa25e9068a858642f4a0bf904824d2666e3224998b6a82ff416ea1eb5043682ab418e216189b8cc276418320d170552827e417223d1985988b4663f762419043d4946615ca2019064482a243fca15b3068b834b413f20b9105fe82cc418321fbb043d82a944833173b045d8201c3c0e2b60900cc778412ea157505fe897a42c320c71173482414145a0bf905c982db24bd30ae50f928586253d30ae505328268c7d513ee9840087a2415ca0c3d0fa989f243e6208b1055885c042f120c890444877842bca24690ef98322c1056162b054d876f45cd21fd304d1885a41ab6080b0f6d82d4c5452175290b4cbf2416a221109734c304c2ea616db0f6d85fcc1016161b06ad8e9042aea0aac9234c30f43ea61e5b056d8bf2416a6175314d4876f42d3617f305458772c3c560b5116c4896a66e0209930b2c4a6a6187a27710fa9486a66e520c3c9f54c30f41772162b0f15877cc2fe61e5b056d85a6c16c634a98ba9892a615fa1dbc9c54c5e341a1928a9861e87d4c15fa0c13149487f4a6e531ddb0bed877cc10160adb0f4d8b2c27a530b911694c7eec166135298ec882b224a5309a30f49875ca52530ae505328268c16c6) (ReplayFast.packedGroup 6 0x1e0b05458772c3c56160b1b9189a8416a21d8105c9829b413720c890b2c8770413b12393840087a24187a1f530fff85f14104a0c25051282a5c3d2e1f370bc78213c2c3e1e9f0acf8767c3f3e08490ae985ebc2dd22f231ed18b04c66461df30fc582dac3cb60adb14128bf2416a61dbd0b4d8566c2fe61e0b0f15825ac2c1636f105ba8dc8c3d6a0a6d0ec08f04e10e20c889609c30f42c7a2a6317718dbc42be60bf30afc877cc2fe61e5b0545878ac5f920b510f17826e417220d19054c82f1416621dd91f71c8d8418f52ee384008d98c69620adb0b6d87b6c13b615db0ef985fcc10160a0b0f05857cc191615cb0f358766c1ab608eb0b25876045f920b7505a887ad413721e1305fe8770414320c890b78859626cc7162b1331c77cc74c70adb1a584a98e16c227a30b15824ac3be6080b05b582b6c13560cdb05ba82d4c196a2161062949e8e6e460b7504758282c13b634b09ed1c5b5410020c3d1991877cc3f161e5b056d8a09419c617530ede855d42d36159b0bf98782c3c56160b0f6a876042e5a0c89065087a8413712f238be189f0a6e4708010b508568413712b238550856e266470c3d0645858ac15361dbd1f1082ee42b720859044182d4416a633d117e44988e187a36c30ef9857cc2c560a9b1b788c70c3b7a3e2105ba856e411d6088305058276c16a527c38f17827e417220b310fdd821ec2e7608bb04038781c154a20c098e1c30f43b7a3e210641856e26d870801061e82dac3cb60adb17e482d4c2ea60afd16a187c0c3b7a169b0acd85fcc3c160a8b0b058dbc43eea1e631f5485a8416a12d4385ba875d416c236f10f3182fcc2fe60a8b0f1582d4417712643840082b94187a1fff19a68315414aa165504aa856f42b2e0b970b5b826dc2c9e091f066f85b7c13be15df0bef87f7c11020d3d045e821bc2dd236dd179e8daf447fa3bfd1481877cc3f560b6b050d85c6c16ea15f91041834541ad20b09194e4820e3d120ae50fa982e9414ca17a50fe982f6c107617f30f058c0b42e9616c90b244a40e15ca1f5306458792c2b96162b0eed8b2243fa60a65068a831ac14d6080b050587dac3db60b5b05ba82d4c5f921de105a8896a277fb221d061c88f74143523fd8f4482b943ea61fff1fde8a9f43fa6257d0ef98792c1236089b0fad8b2242c9216c91ebe83454174a17a50b5c82d8c1ab615f9040587dac3db61d7505a985d3418a60d5d1016879b27afb0c6b040587b6c7ba1257d857287eac3cb60b630b5c8345459120b4b0505828ac18712a7d85728776c10761df30f0587eac3cb6174b05b18b2242d720d149fdec2b9414ca09a305b18796c16b61df305058792c14d62c89068a496f63ea6082b0515877cc14161e5b0fed8adc26d7b1e891bee8a2f4475a16490ae487f241872082b0ef98286c115928bd861c8288c10561df30bcd4bcf615ca17290f348319453ba0b251bee8a4f42f860d2f04fc82e447a39293d84c48f77413460b630f2d8356c3be6080b0ae5858ac3ed61edb05ba82d4c3bc21e9312d487d7c3f2215f905ae8aa326fbb1f5305598ef762ea60c39056d88f763be6082a9eeec7d4c3fa60bdb0bf9889b46ad929dd8572834543f563edd8ef98bb7610560c389b6ec7a2415ca1f531af685f0c6c3a17290ac4879a418ca365d068a87eac10d60c6b0ef985fcc101615cb0b158776c2c361f6b0f6d8887416ea1d7505a987f4c3bc21e6304c98d9826cbb09890fa982c943d66359d0fe98776c17b61df30bf982dac3c56356d0eba856c43cc63c9d05dc82b242bf21f910ebd8f6761a622d9d8b9d87eea6b3b09a31e36856c4433a17f3134e486763d12084b0f158c5141111269d8fff8586c3e36329d854e822b2453b0b5d048e4f2763b221d9d059487c342df61ebb04e34c27611a61d7b047d85cec2b761ee70b738b0042e66159d04394f47613120b310fdd821ec2e7608bb0ebd87b1c15921d9d0f864d876483a17f30b0d87e6c1446221d8fa9822cc2d661f2c9a0ecf04410f5241d857282a2c3b961e2b0bb58256c16ea1d7517e4877843cc60b51161a82ee42f4a16589af6cb3b459121e4b0ef98796c5f922375069782a6413f20b910598831ec178a0d1919b04b3b615ca1f531a9682c942dca23ad1dd685ca444da2e6d1ab685fcc2c360bdb0fe982acc5adb09b30f964d5b6109608db0b6d8222416a61f7104788314a5cdb1e8904d18a4a416c60ca91ae88356a44db15b11e36c34bc131209f905c882cc43f76087b0b9d822ec3af60afb110682b22775b1e891356857242c9123ad8fa98792c2e961df30f058796c15b6083b05b185d4c5d5b09a3055987f4a4d5b272d0bf982a2c10961dcb0f158256c2db6168904448bf2416a61de105a8826e42b0a16589396c7a241296161b0b2488cb63f9208ac9e96c2d8c67a217529a96c2b943ea6342d068a87eac18d60a6b0ef98202c14161ddb0f6d82d6c2ea60b6304d18b622685b0ae505d285e94439a16ee9816ce334405b0b711fe6c3004131231cd0b9d87eec16620d3104c885b4419a20ac90ba085dec539b0abb065d4c7366c1a098890e6c57e41a5e0b9105528571416621fbb053d85cec3d761f67062389336580208549c66c7ffc1a360c9b04ad8236c2db62fc905a9835743cda0c5299a6c200415ca0c3d0fa987ffc506a1ee904f4857a4142e1e170feb830dc131e1f8f052787d3c199e16cf0f678773c179e1f01059e85ba474ea0b530ba982a4c7a1a3f0d1cc682d8c3cb61df30b15856e414ca2d889cc6c2b943ea608b30fe9829942b72162b1346c77cc2f360a229546c34c43f760a7b0b9d87aec3af61f67055382b2458021d9d0bee4fc363bb60bdb0ef985fcc3cb60a8b0f158bf2458693d0d84518568c13463e750ef987e2c3b561fab0afc88dd47819360d8ebd87bec15920cdd0b68829a2441b1d9d05944f0363d120ae50fa98afd42dca0ab31bba87f4c11120bdb0bf982a2c3c56367495fac262415ca08d3068a85a3c174a17a505c88763c16621dc50fdd821ec14f6173b045d87aec3af6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17570ede8a7a415361e9b0ef98202c15b617db12e3cb6242ea539c791638a71e10020c3d0fa9876042be62af10ef982b0c2d861e5b05b148b1e10021e890572830f43ea6095504ef88fec6f0e0a1316bd877cc2b96082b0b158776c3fa60a6504d18e11c1a2a15c90b928d12c2d120c3905a98212c149615b904c985fcc1416165904e587f2c123209d89c23c31ac10160c4b17784811e2dd231cd16ce82cc26f0f0a1315c349e1e2c920c65068a4ae1e3d121f531b4387f4c3bb6083b0ef98782c3f160adb0ba582a2456f60b529b43c2b9414ca09a318838d12c2d120b530fc58212c18960a4b04c9877cc2fe6080b05058572c1056162b05d5831ac3f960d15061c856e42cb209d9050283292620f0ae51303877cc3b561fab1ebd4981e3d121e4b0415858ac2c921e8905728ffec1a2a0c6b04058312c47120a889ffdc7a242c0a0c3905dc832a415122439042548fee3d120ae50fa985d4c15b616db0f6d8576c68961df30bf98202c3c161e4b0415858ac3bb6161b06358592c151217b10b248319419520d151dbd87f4c134621109dbdcb5b43ea52b7b8b2487dc411e2245a9ebdccdd41a292d7b8fc58bbc26af70c3d0b1e878f4127a0d3d059e85df461163509157882a242d123e3b1f5d820043d120b010578833c463b615c91add85d4c15b616db0f6d877cc2fe6080b0eed828ec18d626089addc30f418260afd11cd8fef448b60b529f5dc20043d121d811e4d8204418220a110b088274453d21e130fa987ffc2ea60adb0b6d87b6c3be617f3040582a6c3bb61eeb05f58356c4e421fd30fe182d8c2b4616cd044e828327c7708010f44830f43ffe09fd0b7e8982c2ea60adb0b6d87b6c3be617f304058776c1476098b063582fac1ab6260905b18568c63b61d8104088304417a215d50b6a85b3263b70801058085dc44a352edb859d832ec2e760abb0f938339c428122db840087a2415ca0c3d0fa98d424151216890ed8877044a360c65065487dc411e2395b057e87f0c5a36355b8ba98a7a45b89395b97cd8304c47360b53122d8268c16c61e5b06ad877cc101615cb0b1585f2c13b225a8922dc7d4c3fa60c5305ed85fcc11b53f9b8eda823d25f3708010ba98a66c2bb61dc10f058fdaa47370adb0f6d877cc10161ddb06ad8a6a25337175305fe85b6c2fe61d9a974dc782c2eb5369b8fff82f343b9a0b3e954dc7ffc2f2e0c2d06ab4f26e3d121fff0b3a8bdac5236371b05248355c10ae0bcd12354dc6e4236087104008f9cc3b01331b86988b6742b8d3d1b866e85f725a370c3d057e8ef724a371e8914a485922523708cd04118fbaa423708010f4482b946dd61d811e0d821243cd235090b444f06e3d120ae50fa98d2c415b609db0aed877cc14161e0b06458572c2c561e6b04758592c3eea1689064482b343fca0d6912758289444f13eeb8fba8e14419c536eb8af982fcc3be617f30fc582dac15b6096b1c958322249d70ae50aed88dac3c1615e51fb5c592c2d112f6b8ba68bf2470a21f749db5c26e42b7215a305a848dae3db609db0aed8202c14161e0b06ad87f2c11d6164b17e482dd419120b510f5a8c20446e616f10b2c828644da1246b840087a2415ca1fff15788a5246a1227c90ff083044142216170b4b8795c1aae1f570b6b85804160229e90b748c4ac2d120c890af28faa42b462b2b145485d4c15b616db04ed877cc2fe60a0b0f358586c11d60b750f5a821b415592b2b8eed82f6c3be617f305b582b6c12d6392b85ba8bac416a5312b8ad88998c15ca1f530b15879ac3bb628a90fe985d4c3e661fc30b6d87b6c13b617f304058282c1396161b0ecd828ec18d60d5b0fe5823ac17fa2fc905b182dd418321eb50bd6858b418e2234b0af287f94610215b30f8e8345c2c3209f905c882a942d3208970ae28c3841926096706b3822ec15761e27048e8cf8246970ae50fa982a2410da2499140587b6413661eb9068a4f92e6c9639d51f544d92e3ea609a31f108a92e60c21fd29925c58ac15363e2105dc4b12e3be61e5a9a25c2b6c2bb61df30f058792c2c963d0a9fc5c2004187a268b05e08b02c3be615f30b1582a6c3b023e210ede8216443162d0b19f24862e3d121f530412828942b71268b8f4487d4c711608250512821242da6332313468f68a711728390b518cc2a611708010f4487a043e6208b10624855dc3eee24149985ca22443123d0b964485a225a171e091a0582b6c3db61df304058792c51ca0d5b129282d8a4c170c3d04fe85bf46417175319e88338a78171df31605c2b6c6817172d0ba94902e472626429c05c359475e5280b8f09883ca60170c0119f082aec1976174104c882cc43f760a7b0b9d87aec3ece0aa71ef0497ce1176097a9cf9cdbcc2fe616db1a58487ce1a620b310b688d4a26de71d9b19b949bce19a217409d79c26243c921ff11fe648bce187a157504fe8f88411c524f38f6a8760271e70cf118794a3ce18a60b529879c2bc418a520f38ba985b6c2fe6161b0f9649dce2c961e0b0aed8d2c266e71e1305fe48dce10020ae505c9829b415120c890af2877047f2230809f39c998c2be52e73861e8cecc16c236f10af982fcc2c161df30bf98782c3cb60adb0545878ac2b362fc905a982d443b7a3e210441876e267670ae5061e8c0cc4c4615e50bd28cccc41a617f30b4d876f47c4238b305ba87c0c1906173505a982b6c3be60c8b0b158b0d271670b6b0475877cc14160b8b05258276c15120b530ac9877c266670801061e8c8cc16ea0b6b0475877cc1416162b054d8292c3b7a3e2105448216419421db89919c2004187a0ab504d0876f415120a9b1419c77cc3f153033840082b9446a615e50bd28fb4c6ba60a9b0ef987e2c16d63d8905444d74e187a1dbd1f1082ad416c6385105ba4fb4e187a20d30bf985a6c3b7a3e21141282d8c3be60d5b05c58202c18961f6b0f6d89d4a41a7178b042585dac2db62753854482dd416a60a6d0ef848d4e10020c3d1991877cc3f160bcb05b58796c15b6282505ba8bf2416a61dbd0b4d8566c2fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1691056449efe18021f3b054385d04184208210f824b6fe19a20d309adfc57e41a6125bf842a82d942e6529bf846982ca42fba1da51dc84bafe2e6615b3046e87c742fb92abf85ce85cca657f0c0104c4828f414c61ea5042a8359415921d910b48824a42e820873059d87c8c2e7608990bfe857ec10712d3f8f4482b9416d209690b244a4fe1a1e1f0f05078323c182e3c3e9b1fc262416760cbb0b9d82aec3f763b009e1fc5f5c11a615f90f07887bc2e66090f04c485fdc70161ea5184e82b2277bf0801159182ee267bf0c3d0fa982b0c2d860b629aefc2b94187a1fff0b1e85df4623e2d1f1faf85bf44c1609fd0ba987b6c10160c6b05f58356c1a2a0b630bb48568c2baa16cc9fafc200415ca279f04e88d2c415b616db0f6d8276c2bb61df30bf98202c14161e0b0af98322c2b96162b0ff58586c18d61fcb0b258760476d60d151bcf8596478261e090b78828b45f3f1e1305564de7e143209d893cfc200414023f1f0b348967c2f86082313e187c7a4b3f27731f4f4e67e19c60d5b040587b6c69613e9f8f0985d4c53360adb0b6d8276c3be617f30505858ac13961fcb1e778322418e22f210b0c4fc7e15ca0d150fd5831ac3be6080b0b158312c79de0a88968fcb87c187a16fd130582b347b45311f86a68982c6c3e2e1f95318f26a6c3f15cd058f4987e10020a890b448e3cc6711221f8aed8782c2c952c1f8ad382df2683f15b505be4907e48a20ce29c0fc20e46262301f8fa182df2403f16cd040582faa5fdf1e1d051a823d24fdf3041056d4efbe3d760aa695f7c5d1c11e933ef8fff8356c2eb6080b0f0587dac2fd631ee94f7c767441a131ef85ba85b3243df0c010fb38339c2e760abb0fdd832ec166222ef84c885d0279df08010f5083284610124ef840087a2415ca0c3d0fa98e23c2cd217690af287f943cd2368f189785a0418220a110bab85804160235891a378e9bc2c7a0afd0fe18d56a74df1f531925877cc15b6175304598f92a68df292913d78c92c3be61e5b056d82d8c2ea60a131b2549ebe187a1f530fff858f42efa3ea90ad18e98c3be61e6b0eed87f4c51521753160b85b6c3db609db0bf98202c141609cb0b0d8766c17d60d5b0fe5823ac19c63d2f1297830f43ffe17f50efe85b3413b224989e97c32241a5a1fff1297cf26c113a16cc9497c5d0c16f9312f861e8b2243c96094b06a582d2c2e961df30bf98202c14161e0b0fc582f2c16d61e5b056d82a2c2f161dcb0f1587a6c1456083b05a985d4c102625cf0f1e8a6a24b9f080104c4830f43ea608d30fff8963c158608b30fe9831cc2d2609a311208264c3d261dbd06a685bbc3ebe0a550b2a82e5c136e091f066f85b7c2bbe1fdf044082dd43be2095f0644858742b620c3905dc8edac16a2165905a68276416be0c190ae288e3c2e661f670b7385cec2b760c870f93823ec150a1e950b5287f743eba0ac891c7c56743d4a33e1167082a124b1f0c3d0fa98fef416c616c316c44fa3e11ba1fdc9747c5cec3ecd368f8400830f413d215e9050b87c0446ea2c890ad18f1841295388f8400830f44e1e09010f8082cf4197a2a969387c30f43ea637771bfb8883c5aee16c30f61878f42e7a0b63149b8796c1ab61df304058312c151216890ed88a35a441f08010f4483044142217570b0082c046af62a970b518af4473a937f7840087a2415ca0c3d0fa987ffc15862d770608828441aae160105808d5ec552e16a31cea82b6c3db61df304058776c64960d5b05328238c3fa60d4d061185ba42bf22cd5042b4ddde10020c3d052a8340411020d3d045e8d09a5aef08011ac482a242d1234770ed88d5ec526e16a31c4a876043d420ca116bd877cc2c562edd0edc4d1de3ea63eb71ddb8dedc6c4e3fbd0fe98284c56ad37b79bee896f418713bb78fa98c6dc3d660c390415877cc3b560adb0652858142ea531b79b138fb74456d3eb79e1b8c2dc6c4e22b70ef98a35c3f863136915bc2b943ea61fab056d834542ea60a6516844c2de10020c3d0fa987acc626e1df3056d85d4c15fa364b04388a4dc712a39d51c9bc32843b012937972b8a71a626f1e89061e87d4c3c961ddb146b859243fa6163d06548a7a2786f08010f44830f47dae23ad0b2485dc419521f7104788a4a46bae1df30af98a35c3b02163d05e088b6a6baf1f53056d8a09416a6175305598916a7daf0ae50fa98d89c7f7a1fd315ab8304c51ae1df30fd58a0941a2a0c65128d4a35e3d120ae50f25858ac153616491f108319462892b57857285d4c15b616db0f6d877cc2fe6080b0f25828ec18d62635068a4b95e10020c3d0fa987c0411023b97056185b0c13a60b630f2d8356c3be6080b0fad8312c3db60a891c7982d4a772f0801061e876f46b120a9b0b4d82a243be617f30f5082bc419e20ca1056d878ac11b63f0114794aa5e10020c3d1bf3829547e2e29c704f4857a42d9e286715338f45a7e2f0801061e82a042eae1dbd1ac482a6c781616889e8bc200415ca0c3d14e3827a42bd216cf14338999c14ca1f530bd88d12c2d1217530fc5877cc5ce92c178fa985d4c15b616db0ef985fcc3bb60a3b0ad987f4a6fcf08010572830f43ffe342704f4857a4142e1e17061b87e3c3e9e0ccf0b6787b3c179e286715338999c174a0a651fb3877cc3f160adb0b4485d4c2b62081305e28cd9a7ecf1f530eed87f4c142617530bd88d12a66cf168f055287be41a320a8512b3c321c150e173b045d875ec3ece1f8713a0893324ccf0ae51c238345254cf1e89057287d4c2dca15c9045285a24764e1f8a9433c7a2415ca39a70ba982b6c2bb61df30f058792c2c56164b0b2482a2418ca0ca904dc4e69e3d120ae50fa98a29c2d121f8b0625877cc10161e4b0b158776c18d616490632856e45d5a0d149453c2b943ea60a13169385b942c0a3d271d93c77cc2c561ddb19b8856e27a4f1dab06524b49e15ca1f531b1387f4c14ca09a3068a856e44c521faa9b13c7a2415ca1ddb041d877cc3c161fab0ba589e1a684f08010f44830f43ea639c70b40830441422) (ReplayFast.packedGroup 6 0x30810adc87e44114609a30fe982f343e660d310fdd829ec2e761ebb05638571c3ece0aa70b99823743c9a17dd0ece857d284a30c0105e6834c416620cd10b4885d02a8a30aa50b4759146187a0aad0f2985b5447a1685186ad9b04410161e931e3f581461a061dbca028c200415b61edb04ed877cc10160a0b2bf059e4610021e5b06ad85d6c3be6080b0f05857cc3c961f6b0ac596f82bb230ae5061e87d4c3ffe08e306719024419a60ca30ab9829cc16a60adb0b6d87b6c13b61df30bf98202c141615cb069585aac15361d8b06558586c3e36098b0475829643b7a1fd10b6a82bf43dfa08230ff2875d4153a16ad0f96879c410da1e05042282fe281230c3d0fa992c443be60adb05a985d4c2b260a130f0987f4c60c21dbca588c2b94187a1f530fff82e2c1236089b054d8776c3fa61eb305098e9042ea61dbd0b6d87b6c13b61703058182a8c1a0617f304058282c1aba09cb06558262c11d6166d05b6878643fa21d750f16857c42bca0b052eb05b0463ea61e5b06ad877cc10161ddb0f6d8971ab0230c3d0af98582c3be61e0b05b58796c2b361d75067185bf43b7977e18b8182962afc315f30f258262c11d65be18ec0892845a7e17750b50820c2c7c30adb12d887b6afbc30d130ba95778615ca0ac505c982d4aebc30d310abc9978645c21fbaa2f0c7f7410aa16a70add8291a93c33131041c90b842e7161e1862387aec14f57ee184c48234c180e090704238329c19ce16390b9c8215418d208e50bee82ecc2e6562e185c9835b285c317fd05be5f3862f521fdcae70c28f411ea09830b7a5d38613da093eaa70ce25455e164e1856c8776289c31e9105985e38611a61d7b05bd85cec117617870f938761c10aa1fdd0bb9833929ec31e073bb0c22ec3bf55761861087762cec30989059d832ec2e760abb0fdd85dec16621591056450d8610021ee12dd05758615ca16f305c99d58616a60adb0ef9834ac2d561df905c25a5862de20b9305448887c16a5616184008798411c21d80af30dcb043b016e618f7e85c0c3b797661857287dc43f4a1d84a330c792c1a961df3040582f2c3d36672104ec5898615461dbca130c20042be61d810bcc833c4e34174618bed93502a8c30c3d04818296288c315f30ff98582c3be6080b0f058796c2fb6159b26a08c142bf430c3d0f4594b043be608231e1859e86131243413dd0c30a416615ba18bb087602d74308010ec085f84a74315f30ef98342a87430c3d0fa987b8c2bc60b84a6d0c7bc42c9175a1840082b9419e21f710ec08f2842be60d692e505c6861a5616ab0efc87612834317990ec05fa862c161d80af50c5be410dd6ea1840085a6c1336159b0bf98282c3c161eab0f958582c3b021df906788761285430a9b3d90972863be62d7ab650d42843db14ca1840087a24187a0a0104e08796417a20c830441826a416d950a18400830f413322f210ede8de7c3b014f21854485a2411e26940b390c30f414864740bd90c7a2415361e9b0ef98202c3f160d4b349050c863c167d218acd876f2ba4308710f6a9e5029a4308550bc38311c2e761ebb143f829ec166169218b248b22411e20a88a890c7be42d1d6121840087dd42eea76c10f6a832d46f017621840087a2415ca0c3d0bb49bf043be61e8b0fc582dac3cb629d1061887dd42eea16a10ae0876047942160b0654879443c160a890acd82854ed8216d5047182c0c4d416fc18f44830f42be61e4b054d8776c2c924d4122e08262c2b1652c104058782c3ed6175b0fba85dd411c655c18b7e82c0c3b7945c1840087a2453a20c310428832a43b0215c10f6087dd445621f08b760cb0c4d1825ac0bb60c30f43eea17750b6a822d43b795ac1861e8790c18861dbcb960c21442c9152c18f458562c3be61e0b0eed85d6cb6814cc18600828f417d217e90eec513064b8a0b6abc60c77cc3c9558c18f28820c2d1830a9b0f4d8566c3be6080b0f0587a2c1a96160b131053d0616ba0c08bba0cd2842fb5574196258792ace830abb0ad351d0612861dbcbda0c5dc415115b41a6a08338ad6830abb067352d0611ba17dcb9a0c339c2e660ca71f4750d0618020a3d05f4820643e094d41857287d4c19e62120b2a0c77cc2c75454184ac859e2f2831f75115885a22d2830af104388f282e2831f350ec05450613120ae50b1f85bcc138a15f931c0827cc192a1e950f798b0044ace1f67047385b9c2e7608bb0add87eec2cf617470f338261c2ece08fb069882cc497022c7f056482b4417520c6f0fbc8d3fc1abe22ff0b0e8787419ea0a530649875c42e8a15d9054252e063f060d43067a8357ac7030ae534c0831bc3ef263010fc18350c1abe0cf50663856ec3ff6347eb4c0c259412b26e810b5282154188e1ebb053d8fdfadd0309892940821542f0e0c470b9d87aec3af60a7b2540c2b2415a20d30a940d120415a20d310fdd831ec2e760abb04038341c17f63730a240c262414c60ac93780875ec4afe173b0b0e857ec174e5f01846187f62de0309890564875ec16f6173b045d857ec12f609870eec830242e0a1e44b180c234c14c60c6f1a7f8357c45fe1e1d38008cffc3af60b7b0fbd823ec2e7608bb0f5d856ec3f76167b0b038321c2f0e1f270ee38599c140e16e70598858e4b80216dd06268318c16e66001042a5700611a617dd046e85ccc3d4a0b2f0ac8834643ae217390ed982a12e0030d651bff98006154a0b2ea000c2cc4683a0d0c97ffc5ec4111137ff842a8311c3d760a7b17c84cffe13120ac90b528e7fc2e761fbb197f4e7fe100e1639197f821ec11761e070597856441a320b38957fc76441a1932ff963f82cc245ff2d81047a8b3fe157608c69a7fc30746afe16e105b08dbc4712a29c69fbfc7b441a612f7f8bc38311c148e173b0f5d856ec3af60a7b0b538c6026aff24ef0637495fe11a61d7b047d85cec2b7617870f9385b9c10aa1fdd0f528c9fe2eba1732913fcad443fb93c7f8f6d82d4a58ff159105974d1fe10720d1905974e1fe6c7e1740943fc300413120b3b0ebd8befe2e82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df304058776c17d60d5b0fe988904134616cd041182d8ab4d30aa7263487aec19a25269853d834c2c4d30bfb275482aec2da20c7b0698531a63e4e0aa70b9d87aec14f60d31059885b4450fd48698b1493544166150698572857fc2d8a43a8bfd4c300410721fd9061089c02ef53082311c855ea6147a0a6305be8230c3d4e173b05d352ea6180209910ec88e1fac75334d1054d50ea615ca0c3d0fa982b0c2d8615ff0b9f85bcc1a860d131e96566a6187a1f531b2585ee43c5617f30b4d82f6c3b7a17930fe953aa6131215fb05fd85cec15760b3b0ebd831ec84a20ac8b954c26243ece0ce70b7385cec157615bb0fdd832ec11f664a9869890944660178a9855c9b8a417ed68a98f688234ca6520d3105ae87eec14f6173b0f5d8571c3ece1de7055382534580217330fee85db43eca1f72a994c234c3da20d310fdd85cec16ce1f670ef38594c580217330fb29f342b2531e890fa98309417f171298f4482b943ffe0d5d0454856a41a296e2984b2958a29c53161305825d8a614260aacab14c7b4412b21d791ece8341ab4531e89057287ca46a497229861e8592c43121e0b06818576c16a56c298552834649c617429861e87d4c3f160c4b0b25877cc10161e0b054d8356c2bb674c905a95ff2610021e890f98822c4111177c98fc58592c3be61e0b25e48576cb1116bc9bba087f4a97930c3d0fa982a6c3bb64b48a1e4c2004187a1dbd0b4d85fcc3b960c590b2c87c845cad79c9840082b6c2bb61df30f058572c2c9652c9052c5fb2610020c3d0441856143b7a0a9b0b4d877cc2fe61f8b0ee5829643e420a88a964c7c843d420a88a164c2b942bca1e0904225b3263cba1d72a664dfd24100174c9853985a4c49520b62a264c30f43ea608b306099814416c570c9846987d9c3bce6bd0a064c5cec63997f498ed8820a411821688a7a4c30f43ea60d4b0ba58202c3c161e9b041d92d2644e21dbcb9a4c5a4c3b79534985728219413262b8127685752610020c3d0f74827a42bd21de9050b87f5c149e16cf21b885b24178a78093f2450526173a0872bf24c7a2415ca1f530ffc85a94b0921f7904c785a3c1a324e3104b2985c43b1e1df3056d82d4c13261fd305ed820ec2fe61e0b0f5585d2cd1e15849860087a2415ca1f5338449a224131e69890fe98776c17b6083b0ef985fcc3c161fab056d87aac2e960b5316448592415260d153b3082e943b1e08552718825642f0e0d190f8c9f022d3131e8905728234c18e67489042a85e1c3f0e173b045d82cec3d0e1f6704f385ccc173a4e090ef98792c89e22c890b248763c2cca09593d989a422e9134f0904b2877cc3b1e0adb2c44c264c16a56889a3a88b2245a4d7089857285b94e4120c732b84908249e116f0985ae85f729e13617123388263aae1308d3042a85e1c3f0e173b045d82cec3d0e1f6704f385ccc173a4e090ef993b448ce21d8f04c782564d21224390b6d5a42618020b53054987a4c2e8a0b4f040485d043e324e30a704c7d4c3cb60adb0ba982d4c10260a73043985f0c16c572098fa987f4c3bb642098ef98f49af813173b059d8201c1a0e1e870ba0828e4e1a21744bc04c2b943ea61f330b52997c42fca16e5055985d4c2d1e0adb0ef9913c43b1e0d1935f882594aaa2098eb5f8c21542f0e1f87042385cec11760abb040387a9c3c0e0bfb2718931c2cbe31e890572828f411a648f132788763c62b21df30f258b2242c923d7d068a82e9418ca085504c785e1c12b2173b04038341c3d4e1f670b99938c41a320899051c82df42f461e78b278ca56489e31e890f2585aacd1e376610b24523c615ca08d30fbc8263c2d1e1591068c938c43eca17330fb385cec2bf61607059c87ee43bb14b7184698211c19ce4dd1042a50dc6178a7a70beb8c7d4c3c96174b0ef98782c3cb60adb041d8d7e411c55971b2e887d4ad2e31f530f5982acc641551719fa087f72c2e30ba504b293b443b1d5e7184c488d4415921765132891782cce36bb10600519c6e8e21f52bd38c2f3488e15a718ebd85dec3ef6173b055d87aec2bf616070ad38281c98e3163932385d1c62c561ddb31a8591c688620a3ca238c3004131263b12d6882aec19760bfb2dd885d9415921d7b0b9d87eec1a620b310468829e4aec21740add8d5144a5616bb1869882cc411a222eea9d8cb12c11c563b1aa2894ac42d1e5db18600826241a3261b10b9d87eec2bf60d312270877643f520ba133b085d02c3630989051e875ec3e0e1ea7056483594fdc217f9055d82fec2d0e3131041c91cc4110952b1860082624147a085512b385e1c108e0c470b9d82aec3d760b3b0ebd87a9c17f60a7b0564834c416621f510ba08308410423131041c82a148e631ffd05be5ecc66c620d14ad98c2624147a08d30552834649c6217650fb28259415921d7b0bbd823ec2e760abb0add857ec190e08870ad385b9c626217f90b9982df43e260884a718c28f410aa25670bc38211c2e760abb0f8387a9c17f61dd91898820e412b20b7d0bfc930c63ffa0884ba18c28f417f615a71c0f510c61a3249e0bc18c334445dd58318600834c489c27031846885d02a0631765056882154c3c20d30afe8c7d4c3c96174b0ef98782c15b6083b3de8c5d4c74520b52b5e8c7dcc2e654bd18ebd823ec2e7615bb0f9385b9cdba15dd18f4987f4adba3227f0469537462b4a1732bae8c2a94aba30d190b9c597463cb60adb0671822cc2ea569d18f2d8338a93a30ce7155f8cf82a3a30b190ba0587461a520854a0e8c338c2ea60b5305398b4229da31f530b558776c170a09930fe95eb4616321dd8ad68c262418f6177b25405cb4610aa1ea50b9958b462d5634d12ef05f34611ba1f72ae68c7d4c166a1d7505b587dac3be6080b0eed8356c3fa61ea304715c3463b421678a868c300413120d3105988234415a22fbea7a8c2b942d8a16130f92878128ea31f5304a585d2c2fe61e0b0f15820ecc6a31fd321a8c2b9413462ea0aea8c2a9410a96d5185c882cc29aa30a7b1df7820f2aaa31f530469858ac3bb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bf0ed7820b4ef520b31063d82aecd9b20bfb2bd483464626179458fa982dac3ed61df304058776c1ab64d4106718e90410461fd30bdf889043d9a08ef3954969a4f8325d9936e882aec2b3a09273e22c8a742fb95c458f4485f24139216acba22c30f4a40a17c334c2876f415361e9b0acd877cc10161e0b0fc582dac1a96160b2bc2927e42ee957858400927e43eea61210faa823543daa167f0bdf876041a4209a10f6682b9497523d1d1c0582a3c143e2c89066282a22d30b0801061e9ea1416060ab5357c99a143b021ed524fc87dd2ed0b0bcd2d3487f72cd0b15f3337c87fcaf50b1f532a4285efce90a177505b59abe43be60ca30eed87f4c3e667778ba42df414b10954858611823543aea5179357c562161312082d398285a8ceef208ef0f9985674b4d21ed128bc85f741a621f55066e87eec7a3a173b0ec88cd02e60b08e30f2d877cc2be649f8be82c200415ca1de526a08598c17b617db357c85fcc10161d750f1587fcc3eaa08d50f6a85efc3b02082d069082c843e4217b9047797664b4d24ba90ace8f46c7a395205840082b94187a4df9057987794142a4d410eed82f6c2fb61df30bf98202c16d61e5b0f5587fcc3d3617630ede8228c16060d031b2585c0ca2f217752dac823bc11aa1ed50bdf87604105a17213c5482114143d4df9861e8338c3cb61df30af982a6c3b7a71f924fccdbc4151d71f984008907c7dd60ab512795fbe6187a1fc30b7e82bf43eea7479357c59be63be6080b0f2d85f6cf9f16af985b587dac3be6080b0eed8356cf9f34d410471573e613120b310fdd821ec14f6173b045d87aec3af61f67057d87b1c154e1f0d0bee820f419ba1ead14df82b22eef316a332dc823bacef339c53eac51de63b7a4c1929d882a6ad6f30c3d0fa987f4cb2e21df3054d92f243b7a175319e88e902eaf30c3d0eed85f6c3be6080b0f2d82b6c3d3634a90671545e6187a1f5305818328c3aea44c10fe9539e63b7a3bd105b5559e6187a1f533e3c876f42d361e9b0bf98202c11b617db0629941e2f8f30c3d0fe182bf448b61e52ba3cc7d4c16d608eb0ef98282c3bb609db0fe9829cc3ca5507996848794ac0f30c3d0fa9858f43f860afd0f5a87f4c3d261e52b3dcc2efc1a9e15bf0f97859bc837215eeb9dcc2a8c3d4645b8b1dcc200411c61e5b0ef9857cc13d61d81059087a32cb730bcd2ecc516e68c721fd2bcdcc2a3c17ee0c8f0f87857dc3bee793920dcc2594d8517eb9861e87dd4ab821774a75cc76f419461fd2ab5cc562c5d3608e2a35cd0ce419c252b90ef98792c5a7e5cb8a95cc2dac3cb6597112209f562b9730c3d0fa982a6cbe721f750fb5823ac10160a0b06ad8276c11c60b530ba9829cc1a064bc8af9cc2004187a260b0ae0876f41862098b0ac58202c3c161f6b0bad85dd4c6730b03047150ce6187a1f53202899e442ea60ce30471822cc15fa4c18bc9cc2b94138a0ac50bfb524e615b61edb0ef98202c15361ddb06ad9d0e411c54e39851e8234c2b860bc304bc518e6187a1ddb0bed877cc10161e5b0f4d8c142c4730a3d04698778c2fc61dacb61cc76f4194608e2ba1cc30f43ea61ea3055187f4c74821dbcb41cc76643b794839855d82fec99815039bf6c87f4ac0732d9d18e6500e6147a08d30b9982374e1920ba304318d182cfb31fbb053d85cec3d761d7b0553945c2e7b30ba9056454f6618ea1fa30b2650f6613120c292434577661a620b31227085644440155d98600834c489c226f2bcecc30043f060839366c87f6416320d3105d085d02fdb30c23067157b6612460b7cb76cc262411a672a92d3485ccc11ba17dd0bce8349c164e173b045d875ec10f62b00be6cc2cec3af62200b66cc3004147a1fbb063d85cec15760b3b0f5382fec3fb208390b8c82c6481b30b7d046c85d02beb30cbb05fd87f6410720d5928e859d6610723ee305985ed66154a1f2eadacc776c2fb61df3040582dac3fe636f10bba5f566983208e2aeacc2b942de66c1106715d566a062085526908311c11a21ebb29345a5663e4e2a81234c5c5663f763f81258c585663ece16e70b9d856ec3f761f27047d8c602acb30c3d056d87b6c3be6080b054d8356c19c608e304119898284b316f104225f16610020ae50f928584c2ea60d5305a18590c17260bf927a8824143b821e18a82cd3e641879605984c987dc41aa60889060285e129f3316430421876f2af337fc905eb59e663ece0ce70b7385cec157615bb0fdd832ec11f650d0a1ccc5cec2bf64cc0aeccc3004147a08d30f68834c43f760a7b0b9d87aec1a0e0ac70ae387d9c3bce0c4705538b004c5316e998400831c4160a16ad056082f528d331f27055385cec3d761d7b053d94342a5333d29051758a662e665c990baa9f462b9330989046985ccc11ba1f6504319f4642fba70c9042a875e47b627a193454857d42c8a0d291fe65bc6698324d190ef98796c15b60b630ba985f0c10266d18a58cc262411a60b9d0fd9940c415917d19846e8218c3c996d198ed2905229a331e890572830f43ea608d30f2582a6c3bb6163b0b24876f43fa61665063985a4c3ae617330fce82e742fb96619848e825c4537d7a198600828f42fd21fe90ac787b441a6265e104bc5f06618f65ad10ec882cc298330c3d0fa9980643fa61ddb0bed877cc10160adb0f4d9814416a56019861e87d4c19460a730ede98ea416a577e98415830e48ce167e9844e856ca8fd30d2b0655831acbbd16be9857287d4c2c561ddb0fe98268c14ca0bb8aef4c7a2415ca2c89068a85e9418ca0bf90b2482ec4120969e98b8c82df293d30ae5061e87d4ca9d2163d0489965a4529217530ad18b22415b61edb0ef98202c3bb60c6b06ad87f4c16c60a65168d834547d52172506a88946aa9d3364b3ef085b6c3db677690bf98202c3f360d5b047182d8c169a0a22afb4c20f43fba1e9d1dc85dda63d120ae5061e87d4c15b61df30645820ac2c560a9b0eed858ec3b7a1fd3053285a4c3ae60c3919258ef7c13520b50acb4c7d4c3ffe09130ba982b6c3db6) (ReplayFast.packedGroup 6 0x173b0fb3988329c1b0ae5061e876f415361df306858796c11c65df504e287b1417c1620d86008234c2efa0823042b8345c17220b31043d822ec3c0e1e470f6395fd4b36a0c730b99856742b4a5cf90f86832e412421e34abfac2b94138a0816a3fac2b949e6a1ddf0b1f85bcccaea4af5277a983d4dbea79b4aefad65c498316df58400830f42be60bf30ff98582cb0221df30bf98202c3c1608a1056d825ac2fb6159b303c876f29deb56f50be19fe92adeb0c3d06718fbac3cb61df3054d8e74295eb0c3d0b1e973d4f9ea674538fc5f3d62f865fa4ae7ad83d4f36a0c3d0fa9857cc3fe666850ef98202c1a060ca3056d85f6ca0f160f5b3a28338c3cb6095b06ad877cc2fe6080b0f258332c19d61feb044d82a6c17361ddb0b1d87bac2c361f1b0ecd828ec3ed61edb3412595d692725c75055185cd4d5f26685047185dd43cb6095b3e8a877cc2fe61e4b0665833ac3fd6089b054d82e6c3bb6163b0f758586c3e361d9b051d9a092b8eb6eb52a3a96044f3697475861187f4aa8eb0801061e879d43e6a0b3532da9abe4cd0a08e30ec08796c12b60cc10ef985fcc3c960ccb067587fac11360a9b05cd8776c2c761eeb0b0d87c6c3b360a3b0516876f4d04a0afd0556596d63d4669b53cdacdbc4141d59b5babc9ade2d36b1f530af987fccce8a1df304059ec94bd6b17db0fe95bad6c96a1ea33d5a82cd4e56a6cb533a25ead6187a241f0bba9fbe49cf172b5840087cd4166a1d81365a87b547dd56cb58572959e4a74a0ac535bc592d610020c3d357c99a1411c61f750bba8796c3e6a1df30ec082a6c13aa1dbca79ac2b94187a1f5339ea8330c158616c30f618273c3dfe173d0aff85d8c2de61e5b06ad85d6c3be6080b0f05857cc19161e4b0ae5858ac1a5616ab0f3585f2c3ed61edb0ac5941a410021df925ea87dd42eea5bd5311a8b4fccf2215c10618588d610020bcd301a9a0d4a86a16a10ad0876e2a86b08010ec08b0d42f823c810b2c5a0d615ca0ac52ef085e94f7a960358572835bcbb321ea53aac82e9412ca17ef056297784f7ab21610f5a56f5610021f35127952f566de2170eb9eac200415ca0c3d0fa9858b4918a16f3309285f0cff4a68d50eed85f6c3be6080b05b58286c2f361e5b056d87fcc10361e9b04719b3543b7a75790b7e82bf4158a1d750f2982284ae8a0a730ec09f1e419826450b66ac30f43ea6163d05818340c3ca608b32a428288ad1ab0c3d248a858f4aeaa6b95312a8563c3da20bcd06989dd5690720c7aabaac20043d120ae5061e87d4c2d8a67792cb88e254d2e20cd30459877cc86c26c110ba98792c1a5616ab047185b6c13b60b030b818340c2fe60a0b04e5832ac11d61d750b60876043c32172127a8938a417f21671042287e942c916255840082b94187a1f5335ca9da543b260ac533bc965c4712a0b530669877cc13b66c11069585aac141608e30efc823ac160617030fc2875d42e4216c10ec05ae562d4608e30f2d8256c1ab61df30bf98202c1056162b0fcd87b6c187a1f53061c9865411660a2323388320ca90961958572830f43ca61753044187b942b717695861e87d4c892a08a306818328c3fa61f330611822cc179a1e53293282b6c3be615f31b789c994bb320bf6a24adabe4cd0a08e31b788796c1ab61df3040582e6c3db65715061e87c0cf3720b52ab8ac20043ea61d750b60876043e420a830b4987f4c116679b90ba95f4561002173505519abe411c61d750f2d85b043be663b906758c282922b0801061e9d054d5f2668504718796c12b60d5b0ef985fcc10161feb054d8586c3db61dbd0b7e82bf43aea1e53045095d143b020cc105565d05610021e890572830f43ea61fff0451927942daa1fc3041182bf43fa674790539855cc13461d750f298228415b616db0f6d877cc2fe6080b0af98586c3e360c6b1b7887604198216ad054e87b243f9279b9068a5a796b4d2083ca4f2c2004187a1dbd054d85a6c3d36159b0ef985fcc10161e0b05b58286c15b60acb0f15857ac1a360a5b06a5830ac15d6160b1b78983943cea08a10ec08330491ca4c191b259e6e291cb1f53045985acc2d5960e5840087d4c3aea16c1046a876043dea0d21059085c843e4243650fe9829cc12e60b6d05e694c9286cb1e89057287d4c19a61f3304599ec94b2e21e53061c977843dca0a9304dc8768ccf72168d062e87e742c9216c904169c994d4ca158f266088d84b5a16a6590f794994d8c9726599488b782a4cb1f6f060f856bc12ca0aa53aac5b19611a61733223287d9416ca0baea232c3004e1921f730b9d82f9c3f7608bb059887cec45dd7fa5bf7c97e96a74a55a4b7d2c30f43ea60b0306818328c2eea1fd30475822cc141609db0f2954e963bb617db0ef98202c16d61e5b0f4d9d696fd7208e2aad2c30f43ea65ea50bba82dac11d66af90ef98282c153609db2de2876f2bd4b0801061e96a94156a0b03357c99a1449e61f74ad52c200415ca0c3d0ede82a6c2d361e9b0acd877cc2fe6080b0f0582dac3cb60adb05658352c2c161f7530908238c11aa1ed50ec083484134216a105e69ec94983209c529925ec9615ca1f530669965c4158a5678a992c7a2415ca1f53260c87f4c182a1ee50562831cc14e609730f29876a4102616490b64857dc527d6125861e99d1419c61e5b04ad8356c3be617f304058792c19960ceb0ff58226c15360b9b0eed858ec3dd6161b0f8d8766c14761f6b0f6d9a0943eea71f91ce85a09610020c3d0fa9907143aea08d50f6a85b543dea1d810ede82c842e421f2129e296f1619460d030fe98284c3ca553c58f4482b943ea61fff054198ee42d2615930fe9975642cba0a13060a87b9417ca15b30ed4832742c9141c5840087a2415ca0c3d0fa987ffc3cea08a10ec08230419820ac119b9876f416061735045a87c0c13ea0a2d05a983034115a76290f7282a743fa61589366452316185e1dff0bff9d1142efa16d53ca287dd4e68a674524fc55d163f5a0a2cb3a2c57cc3fe67b458ef98202c3cb6746106715cd161046))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173305ce820f29dbb601d0fec5db762c1636f0ab6ec30042b226f5ca36ec31c41a097add8eb992b745066163aa56ec20043d121d730f1d824ec1a7617f304058782c17e6094b0595826ac2d9616490fb8876a4108a17093a2e82a843bf21fb10ec05bd76ff5a0a31058c9c0c2aebb0d5905ac9bfb28ebb49d104695ed76100a1df8adaec298c17f617a72f805cd761312177b0b8382b242eca0ad10abc5b576147a0bfb0ad39a7a43bb1655d8678829628abb08870b4385fe41109695d8f6c9a0e410021ed91bcf9387282bb1e4b292e877cc104669d0a72ec7a8cead9765d84c987e4c2cfd665dbc7082b228cbb0bcd39545e9762b165fa10f058328c2eb608e2a92ec30f43c960d4b0ef98202c3cb61e9b361c5d17615ca08650bc25917612ca1e44a22ec2f5caf321f8b06258592c3be6080b0f0585aac1ab615db31ce83464e73a0b3704b282564d8521dd916008ba3c2bf5739d8bc29fb249e59639d861e858f42dee5d9d861e87d4c16a61753057e92f2414e60d62bccedea7415c9599dbc5682f5ad33b0c01051e832ec17f608c70ad382df4b9c21743057a87ed42f061741049085f62f53b0a152f8e56a7615ca1f09060a83222e53b1f8b06258292c3be6080b050582a6c1ab608eb36365527613124d1d0469512763f6a1740bc4ec7d4c3ffe0d6d0f36859cc1ab9509d85da85ed416fa16350ba057c7615ca091526a08776c50665798b38ec784cfc3a1752bd8ec262411a61ea70ad385cec15761f270bbd8339c67c21fdd268ec76742b3a27e10564594763ffe68510f099487453360b63067187b6c2baa15a3100f5f87659a22f9eaf0ec2df42c6a48aca70ec56643b01761d8fa985f4c2eae157719ef95d0459116a1d8ef987e2ce43b2ef1279054876187a0b530ba98564c6f115c1d84008358415c21d80ba0ec20042b3642a10f058358415c27ea0b40ec9344b159481d84f682074121d501d85c98354ac03b0c01051e87d642eb26fedb0d682df29fdb0a3d0f8c82264ecda0b7ca3f6c2a8c2e6a158cadf6c2004187a1f53052a859542c3e09df04af875d4d5f20b6b0fb5823ac3be6080b05058776c1ab609db20e85c7b63d262a4aa8f6c5c843e420844a0f6c308cb7597eed851e82fec2b4e743130769a7a2addb09ed342859bb610020c3d0b2a825543ebe16ef04f682e4cbbc227ef06b65f3b6dd5a08d2ae76c28f42ffa0a03041c5d3b6494258c0aa76c7f34166164edac76859fc2fda093eac76d23b43dda0abea476c57b4e9c170ed84da82bb2a1db0a3904bc583b616b23d80a076c30f43ea616e30f718254a9edb0bff0bf6822faaedb15ff0bf685cfa8edb0c3d0fa985aac3bb6163b042287f4c2e061d72a1b6d118418797d6d8f058208cfa416d6d8fd285e129adb17f305455d5b610ba73acaab6c7a2415ca1f530f25879ac12361ddb0b1d859243fa61fa5052e875cc16da1ea30b5a5d9b6180216bb0bfd85d0411b21fd8ad36c7d4c3fe66685040587a8cbd69626db23882aba84db1dd9052287c12b8db1591068b5b1b6eb4a0ce2a636c2b9415b61edb0ef98202c3c960c6b169f8345290db08350ba05c1b615ca1fff0fbc9434412dd7fad863d8241c108e0a31059c831e410a967adb9dc87d4a8f5b712905b65eeb63e86292eadd6d9de4a9596bad849a823d2975b171333f45ceb611c61d7332a08796a875b08bb0543856bcdb5b0d19055282212eb5b173321cc87d9acb5b0aa50557516b6157608470673896fad35b0b9d0ae68cf82e35b0aa5068c87c12c35b0c990ba0506b615ca1ec52b5657ab62cea522cb756c7ecc2f394ead86168b602ed5b1fcd36a855ab6c2c21ed8b356c7a2415ca1f25124085c4c3d0a1fa50482859c42c9142ad8528831443b455cad840087a243e620ab13856552b6ca5a1f52b256c564c3d2659b4bc56c27142ded58ada85682b92d15b173b0f53522b63b6a1740b856decb42ded50ad862287b943f0940ad85ae9da12fe5b0ae504f085da43e114f2d8572833143b09572d857287b942bca5798bd96c7d4cf25a632d2996918b4cef1532dbf1682b92c65b0ae5061e876f415361df30f2d8238cfc5a5df4b296d66d419a667ccbc96c30f419c61e5b0ef982a6c3b7a0ae52f169f8b6138a0bd6af16c30f43ea6163d33bc8334cbab2462d845985acc2ea616db0bf98586c1959522d84c482b94187a08d326e6858943c4a0d2505cf8797c10aa16f30fc3822ec3c0e5dcd2016858f48f99402d8fa9966d419a667cd1ccf85f0c104663ccb3e6d1de4187947cd8fa997734cef20cd32eac85f0c184663cd844f824bc172208b8aee6c2b94db9b09c504075373610021e890572830f48fea08110608828442c2216170ecb85d5c3eae16d70b0082c043b121f890aeb85bccac9a163d32668338c3cb60d5b0ef98202c3db654cd0f7282b146496584d044b553367ba26778b266dc334919a53a537d295ae42fa148cd84f08205ae19b1f5334a69f534cef20cd30f998308c11665971042b85d4c3be6082d0f6d82a6c3bb6080b06ad89c84bb321716bea6c2b943dca09c5056287b1417c208970685877cc6496584cb4a6c30f4a74a6fa5357c8238c2eea0d5b0f818202c3db657f505a95593615ca0c3d2826921343b7a0a9b0b4d877cc2fe61e5b0ee5878ac11c65df50f7282b143d8a08970b2c826e4b09b171720dc8345a909b7ef90b6a8fbaaa09b0ae5061e92634a5820ce30f2d8356c3be6080b0f35827ac15360b0b0fb587b6c3b7a6d8d060a827143d8a1fd105f05b6363ea6260b2cda82d4c3aea0a730f49859cc131a1eb4a4c6c2b94187a17c32c868578413c26a8d0ede82a6c3be61e8b0f2d87f4411c60c152efa5aa3615ca0c3d0b7e87f0c15fa6b0d2f8687f44182a59b50ba98a7a415b61edb04ed877cc10160a0b0f358356c11d61d752ec887ad2be1b1e8b04c5877cc10161e6b0eed87dac3db660790eba5ac3615ca1f53249c973443ca61753060a82b143fa27c790f4587a8c2ce61df304f582632b21b4e0d04118215c1a2e082d05c882cc43f76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae5317185cc43e6208b1065882ac43fce0837045b87adc14ee1d77047b9e6742dd215f93d7187de42c2a09e5040a824dc2c6e0bc5222e5eb8eb95a0cd53e415ab8e9a821ddb0ef982dacbd0562e3af219530ce78615f9057285ba491c617d71b789380c3c2a0815336187bda91c70ae53fb185bcc3c2a4e0324fc5fd8e178a7362afb1c5a0c3fb16f638efd877629ec70d5904689b5743fb216830ebc5ed8e1a320838adb1c2a94c8e16b63858c87a441971736385729358c182e36f1270182054cd861dd6a6b1dba8c191e0d0f0507857dc3e1e08d50572877dcbcc61d75250182054bf060a8eaf31c2004114255c3066082b04151e67a3054d85a6c3d36099b0ef985fcc10160a0b0f2d82b6c3b9617db0f95918f415ca1f53291687de4102a0bf705a985d4ceffa0d130509829643bf21fd3361494d24d68567a38572830f4bd461f79040a82fdcfd461dbd0f81822d416a6090f05e682d748cba0adb0b6d9a56458021df30bf985f743fd6161b0f8e828b411597ea384118e7cabd47463d29165ba8e15ca36f105b085b842be60bf30ff98302c2c164e030ef985fcc10160a0b0f0587de413ca08150f8582dac2dd60a1b0f2d87aac12d60aeb060d8566ccd866f230617877fcc6456f238600828f416aa1755063782354dc4608df05e687b4416ba5323998d82932c64769230bff9748afa4759230eba5748e2efe08d53711859fc179a465d2d3482d7442815923b111830f2d24717ff0477876bc2efe5e23064a87a549f855e23a7119b0a2dc4760230eba5388e11de0965061e823543aea6023051685dfc143e167f26119888e2e6a1dbd04119210c191a0d62a611c30f43d6a1f03064182f34b4d20b5d042285f7412121f1d04565808e187a0b35045a827d490861dbca7e1c5ffc11de177f2de1827cc13ba5d98ade1c2f34eab16bc3860095d74147973c385728797c2de66dcd2ee15f70e3d060944aee1d9b0c101d6dc3bae187eba9b87082320f65d70ef386092eaae1c200417c253a10ec05e70e18020bcd0f68834c43f76087b0b9d822ec16760d070f03859e499860d590ba059b0e6de216e10af987fcc9d061df3040583354fe061f0b0b7582bac13ea4842a661c2c643d220b38aa61c2b94868616150f0a82054918568c3974787eea918760c33fc182a3aa1870ca733ee5830e11aa6f830fba5fd0e131208d30b128789410a97743b818828c2ae87090739ae826942b2208b8ada1c2564c8b96b4384b285fda968708010f4482bc4690963439c428760286870801061e9380cfc864d410eed85f6c3be6080b05b587a6c3eea1775066a9450e15aa1dbd055a87602fc874a032f415790e10020ae5067c9380c49425243250198e0c3eea1775056a9c90e2d421d80a921c2b94122a4d410eed820ec3be61e0b0f4582dac2e960c310bba822443e223d60a421c7a2410462381193085f2419217f83af4197e0ef0060c3cb7c1c20043d120b6b0475877cc141615f30f258292c151216892e908d092c7076e83169f8792c1a961df3040582dac3cb61e9b36365160e15ca091526a08776c2fb61df3040587a2c3fe624a1041857a0e11aa1f74b741d0cf410614e83861e857cc3fe6160b0ef98202c3c161e5b056d85f6c2b360b533bfe876f2f9070ae505eb85bdc138a671cba41d120ca9075a6d0fe199d12890736f12c815e20e16d61f6b357c877cc10160a9b0eed8356ce8717f03861e87d4c2c7a7d030ef982dac3cb60adb0ba98304c15fa09fd06b187dd43d466bc91b785f40e2be636f12c8187dac11d6080b05058356c13b65d9cac81c20043eea177504ea9c502a2070801061e87dd42eea0cd5056a957f29c076745061187d4c3fe6436d33428202c19465eb4a501c30f43ea60b6b0fb59abe43be6080b054d8776c1ab6540386718208c18464eb8bc01c2dac3ed608eb0ef98202c14160a9b0eed8356c13b60b533afe9dff6187a1f53068185a4ce8ea0d62adfec30f43eea1d750f81917f2a7fb08011b7887dd42eea0cd5056a8c8cc3b0175fdaece876f2abfb1f3532fec5cd45f0145fd861e8dbc43cea160b3eb683032e3fb08010f4482b943ffe0c81054085a043fc208110608829242fce16170b4b8765c3cae0d570fab85b5c2c020b01293e85de43ef208f90f0a82794102a1717068b85ba42bae0bc5207e918f4cef940fd8bcb8aa6cfdda0abb063d96b44b8da0b30b3bec2f343ea669590bf687b44bb320d310f99856943f7675590b9d825943af60897258c85f743f3a0b5d052b9778417260adb0ef98572c3bb6163b0fe9875cc19460a590ffc9d582ccfb0989046985ccc96e215a50bb295b741591527d857285b642dd26c7d2e3ec5bcc2bad6c7d8572830f4fd7a71bd0b769a6f42f2e161d0aeb8205c14ae66bd04e29a144c95a0b53154d8238c15b609db0aed8228c3be60a0b0f058572c2d560a9b0eed85c2c2c9636a10bf085c5cdc5208970b789a584191277e121645a6f6178a463d2f565c6f6ad7a167505e297af4102d7ebd8f7c8345abd7b15f9231e8575c183a4dccab5ed9cf42f2d66bd857285da43fa21e8b04c58562ca5821df304058782c15360c5b0eed87b6c2eb608e31b509d0e4b27978bd8eca85e5458021f67067385cec157617473a1885734de7b0a3d34ce87d0c3c0616f4b39ec57e455364ead055d82f14e862089934ce54cf618467a5d0fe950cf63d16098b0ac594b043be6080b0f0582a6c3ed6175b3ad2564f615ca0c3d0fa982714bc7a1dbd06818328ca4795e3d861e87d4c2c7a0afd0ed1829cc12a5463da32e8b002f47b083d2d1ed52743fb96a3d85638571c2bea1e4ca91ec7f4c11660952a11ec5dd43eea1689054482f0413421d80aa1ec7a2415ca0c3d0fa9876f4194617030f6c82f2c2f961df304058776c18d61fd30fe2820941a2967dd84c482f34f7bb1fdd046e8337497bb475d05645cf763d120ae5054d87a6c3be6080b0fd58352c59122786aaeec7c84a8c165dd86718238c184667acaceec30b41abd69dd846985e1c148e173b0add87d9c2d4e) (ReplayFast.packedGroup 6 0x1d7b053d90f2e1a620b310fa88d4a2db9709890f9382a9c2e761ebb0ebd829ec12621d91056485d94639951cba1a582472c39708d30f79827cc185e17ff395485ccaed97173b0b1382472cd9708010f4487a842ee21ed90b249e304179552cb84d985ab2c5970989046987b4412621fbb063d829ec2e760abb0f5d875ec1a8e15c70fb38779c124e0aa736e88247416ba17dd27a5c76742b3a0ac90b9985d947b6238b118e65ad2e3ece67990b9d94a62a697174d0f9a85dd286970989046987b4416ba17dd0ece85674159217330bb28e02c10c63db134545c52e16620d3130a5c33449751414b85729992c119a60c32629824542c2a761cb325c2b94137e0d4f05df9b12cb8961f790b3785efcff16679916005712e871617beb625c20043d120ae5048a935043bb617db041d877cc10161e0b0fc587fcc2e9639d8bfc5c2b9487161f790b3787cbcf6b20bc5068c96cc479226b8bbfd692e2e15760bfb29c5c569ce3a5638b8ec1829d2871708010f449fa2c2ea64d8b856d8576c68961df30f05821c42f6215f30f258592c3b02164916449ed02fd1708010f448284c3c264c19141c8e2546616288918ec8e052d5174b43054452a2e119a71fd262954a2e2fba0989066e82b243b22093114df85e343d5a2afeb245c7eec7f02488abc45c331c2b761ffab445c7a74de65488b84c4962cced0a099d1fa05022e15ca49e90b0987c942ea60adb0b6d87b6c3be617f304058792c8fd14b0b8b12878941a4a6dc2b185d9d842e5d430b840087a2415ca1f53066987c9449021fa50b24859c4193a082927148b05c13821fc30f0c5042e11f64bd10add85b9c58014e0ba6f99d02c179a1fff04e687afaf4172c89390e5682e131208d30bbd8329c4e820d1d058e85772f8171ed13af05702e1576168705e29b6b2e8170c3d0fa982b6c3db61df3040582a6c3bb60d5b2a018238ac017084d0bc88288411e95ff38600828f42dea509d057a55fce3c1a083cb3f9c27143e1d47f38ec88264444015bf38600832ec17f608c70fec82bd42dea0c612436577ce2f421740b6f9c20749be7175305098784cb75965f384c48234cdde60d1d058e907cc92e61ddd0eca93dca83e71f950aca93dcc2bb96ef3ab7985654aae62740ab79c28f4eee65773055d85d0c3e862c1ea579c2d74e1d972f3854d8776ce87162f38f258352c2e961df304058782c17961e5b0ff987a6c10764d4104718338c187a4661373095ab281e70abb3fb9c329c19ce2c0136e853dcea1660ca6bbb9c339ceae55773b6d99a6cc58021f67067385cec157617470ad39bacac6e708f50ba38231c2e760abb0fb39d5ce580254b2aab9c75eca766177aa2b9c234c189e08cf0fe79d6b292e70989046983474163a08cf0abf82dfc2d7e0bdd0be687c9c194e173b055d82cec3d4e08c73f595c9ce5e821fdca939c571c3b8e173b045d87c9c11ce6dd0a639c25e43e2a0b78aa39c341c160e173b045d87c9c16f608e73d1e5c1ce10021e890f4d8566c10161e0b06a58582c2c9239410ec059ece3ffe0b0ea3d9d77441aa57bb38eca96ece2f2a2c010fb38339ca767173b055d85d1c81657db38bae87d7497b96db38be69ec74a96669b3055d8231cdd6579b38b4e85f542b5969b3865d8bb6c1576177b06739527467c17eb3851e9eeb4dd670c01051e85bd415ea1fd5041a9eace893a0b7cad59c262419762edb055d833742ef66f3334d682b22b96716f133765b2ce3c967d710ef9965c2a967177b06538339cb47a33e0ac59c2f34d3c968b38572827141a865beca859c2aecc16708c72059dbcf4e8617f3386a1828fabe670c1d06075bccee68208d2a799d1d745b217733840087a2410620c310f8882244bcc16b338bbd9430a96675c1d0f6c8276410020a890b4487a843b821d80a699c7ffc3cee0ccf0b6f82c3c2dfe5e4333615a4ceba92082ea499c200415ca0c3d31e9829543caa16b70b0f8340411021f7505b585dac11d61df30bf98282c17161ddb044587bac149609db26a09af4c19f21615040a87a243ea60a3f05a985d4c181e0a890b4491f4c3fa61e9304c9877c42b120c910596820328fa71f530611832cc3fe96bd38572828fc181e09c52df658f4e3ffe7cd30f748785c186e178f0fc78293c3e9e0ccf0f6782f3ca24276d2a4e9c32a42ea171d3851e83464626208390eec82df412b21ffd22ae5db4e2dd26ae30417918f415ca4ad304e2827da95a75d4904fb5cb4e18020a3d35b193d8c2e817cd3857287ffc98a61e770f4f9790c96a60823066a87dd416d6176b0475877cc2fe60a0b06758776c11161eeb052593504c9261615040a9d94c8aa63260a5a9d354c3ffe0b0f2f4182b9494061615040a9830a9aa70ae5067982bcc3c2a6652a2a9c7a243ffe0b0f0b449748413920c90a8a9c2cec1976173b055d87c9c2ef667dca729c2274aca576538446827d2aca70b130ad95994e10020c3d0fa987f4c9c061ddb0bed877cc10160b6b0f4d87dd4a2861774a629c7a2415ca1f530b6c94f8c3f8a08250f9b82e24109215d33f49833e415ca1ff704f085da4cf260a152ac959e4e10025e8305b587dac11d61df304058282c2be6098b05258a74418620a890f888e4daab270ae53cc9827142cbd79938572834543f560c6b0ef98202c2be61f6b29fe5fa4e15ca6b133c498597c2de664930ffb82b94138a5e83061e82dac3ed608eb0ef98202c14160a9b06ad8276c3b7a2fc504715924e19aa291aa249ddd84150d78938b2f82b94187a16f30ffb8dbc4138a15f30b05877cc3c161e5b056d8566c19c608e305a98208cc0a16b138572858543c2a08150ffb9584c6de216e10af987fcc2c161df304058782c3e160b6b0b758796c15b60aeb0acd832442cbe0b53046a96ff4fa4609f4ab09c23543eea0b6b0bb5823ac3be617f30505833ac11161eeb05258276c2d12165f0ba982cb43c260871340983244514168138400830f43ffe510305b5823ac3be60a0b0af9827ac11360a9b0525876043b7a0a8905788328412ba47eca9f1c20043d12))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae4ac43c30f4ce0e09bd0fbb822fcfe0e0bfea043c7e7412d97f07840087a2415ca16f320768ec549b15670785729076c12be1db70b8f834fc3e7e0cbf04a782edc1abe0abf0b79857e4d8b60c012d34989a48cba40fb0b6e9a3ecadf61741370385cec3f7644e10b975b81e13120a3d04698298c3af609fb04038351c158e15c70f538299c2bea59fb050e96fec1a626a3d0526821ec3b061f6d0bb6822ec3c0e5ffb376c82b24639a08330bb28318abff709890469824a4173a0d290b9982dcc8072172eadfdc26242da21ed10564858a41a524251043d822ec178a1f190543934843bb23131213682b62b3f70989377d85b441592099d21288247418f60abb04935bbee147a6a3d31c582932adf70c010469833441a621fbb063d85cec15760ac70ae39a8f4124e15f50526821d410c2091d0f4e826742e660b7318e65a3ee13120b3b1b1f85cec12522d28a07dc234c2fba0b5d046e833742e661f3320bd96dec178a7dbaadbdc300413120a3d0f68834c43f76087b0b9d822ec16761d7b05638571c3d4e09e70ba082b242bea53d90b6482df42efa6f18a0bdc300413120b810fa0971ec3da20d310fdd821ec18f6173b045d82aec3af6287f057d8249ccc320ac8ae3dc200497560a6f2a708760416421f2105e287c6411a6088d2d34989a48cba17dd041c8c4c416ba08dd066e95ea4127e17330bbe87ccc3d4a364b26909dda4174a59a905a95f6eedd7671bb0598834c4b4d20cd10b6885f7450fe0b5d3b655a6ee169a565926f95c6ee18f60a7b055d87aec124e0aa73e225baee11a60a632d34989a48cba17dd046e833742e6608930f529c2ec1a621fbb043d85cec117608070f538781c10ce09e70b1c96d8c10e65ced0f915c2ee18020cd1318585d0281770c0104c48234c16761d7b0f7d87d9cea761741056485ccc2fe222a0a59dc589c124e173b055d831ecfa770d310598826443b22753b86009f3641311653b8b4e914eefc56583abc9dc300413120a3d046987eec10f60a7b0b9d822ec3d761d7b0f5387d9c15f61ec704f382a9c2fba0cdd046e82b242e661da50ec88a6fcb8d6097104d682df42e8230d10fd18336484d5583b860082624147a08d338a5969a48cba1fbb043d85f742e7608bb066e823743af60807068387a9c15f61ec704f385ccc15921da50ec88a6fcb9f25c6b04b887ab41a460b7d0ba08902c14721fa306688336412f141dbb56d91b6cadb65adb0b278247cd9b556db841b822dcd9b546db86178797cd9b55adbb16d82b92d5b70ae50ebb8577c3bfe62db8b7990b6e871636f12a709026ad9b7098905728234cf3360b610b709c16cc2b60c5504db8337c3fbe0a3f0b79857e4d16608cd05af969a48cba714b0fdd831ec2e760abb0ebd8571c3bce0927334d9472c123a240b05ae85f742b3a1d9d0b0685ccc159216d1047294c8c3eda31ccb0adc20043b0215f30ff98582c3be6080b0f0582b6c2fb6159b26a09e16c2c7e1ef70bff85dfc2bf24a8b0bdf9b16ee2960c7b055d8249c8b360a1d29f55e16e187a54e11c4a904ac2ea5705b8400826042e621eb7053b823dc2dee799d0afc92a2c2f6e6d9b043b969a48cba714b0fdd85cec3af615c70ef390d2c50696d9b8bd69c52c18f60abb04939166ecd36091cbccdd28acf6364ceb057291a6c18aa09b7066f87f7c147e16f32b8d97a84a636669b8b4e9f26a8d376c4b21c5858fc3dee17ff0bbf95fac2d3a15f93e4dc2624b4d2465d38a585f743f76087b066e85cec11761d7b057d82b243b22157114df5026e2be638950ef98a0e415b6671b0ba955c6e157224eeb38dc30f42c7a2d04bd8dc2b9416be17bf0bdb85bcc8715531b840087a2413120ae5061e87d4cafd60a550b2a828fc16ea16f3345982dac3ed608eb0ba68233467de1df304058282c16be1e4b0415858ac3bb60c6b05258276c59120b530ba985a2415120813050985ec43fa6164906398599414e617292d14832a416c60b250be1830e4613a0bb90564857e410de1d91316555faed8966a2b0afc94fac123a0927055d831ece29553eb85e28300413120a3d0469969a4c4d2465d38a582d743f760c7b0bee85cec1576159d0ece82cec3af61efb04fd8571c3d4e1de7049385ccc159251cb0b688239470160a691ed885fc416fa1741056c832643bb14ceb840087a24187a09810f98822c42dee799d2d4e87e2c2c9672290ef98782c15366f6b8aed8b2c29ed708010f448776c17b617db041d877cc2fe6080b0f0587e2c3d56172b0ba58222410e217b106389ae842c921df90f909d982b2d70ae50fa9824543fca0d6916449cf747f7a1e4b0ba5877cc3c161e5b061d820ec16c61fd327298f88294d708cd26295c9ae12b2096504a2589ae3eb20b7ca135c201c1a0e50ecae35cdac42c461f0ca635c5d34f106534aaa35c26243c92092925a083392b0d709890ece828a4537d706b85cc87b62a0d7179516009a30c12617fab863082bd2bf571e4b062585f2cef572c89259955eae169a65dcb3d5d4c8c3f7615f50b9d82b1ad7571d911f0852eae49de0a6eb9d5c21c46896552b219550eae18020a3d0469932acd2b27c190b9982aec2b3a0cbb05fd8569c2fba17413338823441ab21fbb043d85cec11760807068387b1ca5560a390b3c85c543fb260ed180f54aae17227eed069185c542e1a0b8d0ebc532ae3eca0c01051e9f06415760cbb0ad385d04cce208d106ac87eec10f6173b045d8201c1a0e1e070b3c875e4147217a33f7682e4416fa0a95049185c641971432b861e85d4c3c260a130ede930646615552b854d87a6c3be6080b0fc58352c7a15492b8f68920aae257438b0b1f544ae2e761fbb38a5504ae5a0a1dbcbf15c2cec1976173b055d87eec19f616c70f9385dec19ce528ab515d712c945708cd24995c8ae17221722a915c31bc3da22b91049887eec10f6173b045d875ec2b8e1f670f6382934a93a0d0ca415d3f2ceee6527336e582aec149a157b066e93d029f970989041e92f44e4e567cb84c4820f460161f27055385cec3d76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0f060b858b4131215f92d349c52ce34e4b3b0fdd824742e760a8f05ae875ecf27217dd1c058dd02b56f0ae504e2857e4f96e1dd720b358ade18021da106985f2de2c7e1dd706179b16a996f775505985d2de102e09c50aeb592de3d120ae5259b87f84149217e70b0b85a5c3b2e1e570fab85b5cae6e17790fbc9395aae6f08173d9b96cdc8c8d7b37a6d396cde2f2a5417160052cde18020989201b9f35c2e6216b104d882d242e920cb70bbb82bdcc26e1d95160087d9c2e760c8738d6878dac26f0ae50f7b85bcc846e0ae50afc918dc2fae4a3721c5518de2fae0ae51b789e49c946f1f79069b878dc17225036a11bc57e415ca70370fbc834dc3c6e1ed105c8824c410f608bb054382f14e3597037b36385f5aa06f1ed139eb824c2806f0c0104c48790412821e1104888344416221f4904648335c13ae15f936eb5cf5e3f760a7b0b9d87aec3ece0aa736e85b75e12621fbb043d85cec117615c70f5387d9c3c0e1ec7058b828f411a656d70b9998b5c16fa08dd05d187932adaf159d069185c328daf0a3d316b82df416b21679263985c54bec562d7849185c643e717cd7860082b94147a62970bbc87de4c1ae0d5505aa85d541a3e0adf05ef830fca45560d78600828f4b6ae0be90bf48313c119e087d0f3e8563cb6ce7c18adabc28f411a645973b2b8270c2b861dc305e1834cc177a0b6f194887abcae860abb04a382cc410f608bb0f0387b1c3e72170d058682c642d3a1e34a72bdd69cb4ad765784c48234c842e6f9725859695e96766b4b38a58b0049f961fbb043d85cec11761d7b04038571c3bce1e07334d9472c123a0a2f0b1c82d742fba159d0ece902ec154a4cc2b7cbc3004147a08d30531878cc2f7a0a7d0fb7856bcc4d27c19055d832ec2f4e08c332cb835642e820b1905e2820e2cb2f0d1905ec5165e131208d3068e82c742e3a157f05bf879bc195e0b91051e87b4412621fbb043d85cec117615c70f5387b1c3c9a170d0fd197b62c52f6897053b8233c2d3e0adf3893823cc2efe79272c4b8dbc41a1d5897a1c58343ad12f47170be28213c3c3e1d9f042f97c5afe2f6d17160057c5e2bf275a72a0b8b004dba266c70ffb51c5e85ce08f3064a876542f2a1ef304f99985cd22e08b732738797ada2f09890fb385b9c43de173b0add87eec11f643cab48bd505c902e76173f0b9e49c6de25e16bf0bc77fcc3955e1784698323c3e1e1732bb0bc75dc11ee2c00b30bc234cb3ce0837045b87adc3aee08f70b99944ac3ecd42178f9382a9c2e761ebb059d829eca3cd54178fb385b9c2e7615bb0fdd823ec934d4817860082624147a08d306aa82d542eaa0d1f05ef830fc3f7a17330fb38239c2dce173b045d856ec2d8e1fa70ee3823eccbce1d9d0f6e82b242da20a4cb2f3c298c1a1a722b04865679ec3ce69a70f2f5279e11324c31041c5479eb44e0c00b0f3dfb9ce2560a0ebf73dbb9c2b9e4572b773c28f411a64ae70ae182f0c3bfe1f0f2b8d9f02c16dd4ae7b0e5919745802438b064750b9eface43673c73822dc15ca1e5f0b799939ef24e36f104075e39e18020a3d2eb3828f4fece157d26d35839e3c160aa33e905fd9e18020a3d26d382fa42fd21fcf043e879f4eee65b67855d82fec2f4e0a630afc8230c17b14367b36392c9afacf50672ab35759e16aa175505ef830fcb8cd55678f2f9699cb2ce66c705475659e2bf20a3d28b3855f4e34d5167b8d387f3c82cf410b27e582a9c3d760a7b24d35d99e134a0b38ab33c2cc453de67caa333c2004d8ce0c3cad33c3004147a0b550baa82f7c187e0a0f33639719ed7564466b633c5d34f1064c6b3a41997f42ee9446784c49042ca4e60ac90b688337414995067860082b94147a16f32cd394e9cfb4e0b550baa87adc17be0c3f0b208283c6afe16f9249554e9ecd8e1f0f0afc91a9afb4f4da7041b90e2c2bed4da78afc9c69aeb4f1f27055385cec3d760a7b3e9d5669e116e69a7a1c58203a934f21f304c45c69e131258b338a59da143b3a1fbb066e89e429d4f160f2b6395a9ee3fa08cd042b51a9e2bee0c8f06008262411a60a0f334d92cece2965a69232e989a43f76087b0b9d822ec16761d7b04fd8571c3bce0afb0f639ca1c123a0b5d37849472cd38d4f27861e82b6c13b61df3050582a6c3f96706b0ede52c9e102e1f0f0afb8323c141e080f0beb9149ada4f1f530ba982d4ca43a0a1338f65149e924e5926bc93db09ce44d5927a53585afc944d4927a5139c49e18020989046983474163a17dd0afc87c9c154e173b0f5d82cec14f65a2786989e0c416614a278afc9089ae44f0c3d0b058e25486414227ad34989a48cba6026b613c30f42be6160b0ef98782c3cb60adb0acd82d4c2ea644c9057e8bfe2c04f56c7259d9c52c3f76087b0b9d822ec16761d7b04fd8351c2b8e1de7057d87b1ce50e6dc705fb9472ce30e793ab6e3c3004131208d3055c99a6c123a0b5d0bee9a71e2b3a1d9d0b99902ec15920b8104728e02c7b620bc5118099382ad8f4a6b0f0759b1e3d120ae50fa99191c2f8a1fc5041283094144a0a970f9b832dc2f1e084f0b0f8787c2d3e159f0ecf87e7c10be08490ae982c7c2cbe16f32ea38dbc42be6160b0afc92a2c3be61e0b0f8f8796c15b6159b22a385d4c2f5e1e1311798b9caba8f4a2b0f8f9551c2df24546aaa3c5ebc6bbe6646a2a3c7b441a624b3b34ac99e64f8321fbb055d85cec168e1d7b0ae38779ce30e453b28e55991e7f162e72a323db11c186e1f8f0fa787b3c3b9e0bcf0afc9091e15ca082f0b799a4cad88f0c3d0fa992e1c157a16bd0bab855dc2e7a09d30b9f857fca08f0ae50b799d87467be1e5b06ad877cc101615f30fad8312c3db636f1130f82d4a970f08012c4385a042fce16170b4b8765c3cae1f57056b85b5ce3fa179704668215c2bf2788720c35c61e131208d30b6e93d2a830f5a69232e92cece2961fbb0b9d875ec2b8e1de725438575cca7651caa543ca0d42bad72878600826242da20cd130a582b242e821d9d2c3582ca43c4238a90bee5e21eb8fa) (ReplayFast.packedGroup 6 0x572f0eca85e5458021ef304f99a27aa93f080139d587604a8de63aeac4fc30a4e7b1689f8600828f413a25f1f06aa82d54d69e792eaf8fd15cc8cb96f1fa41c9bdba9e3f68ef061e5dc7e2f9a6372ab8fc2004187a48af0418829443ca27073348f877cc3cb608e33a1c82a8c17b6083b0ede85fcc3c165483054585d2cc23d691f8400857cc19161e4b308fd09bc3b01411f85729380cd43e091526a08776c10761df30f0587a2c2e967732b50fc7d4ce5de2d3f290fc792c2e96415d0ef98782c3cb6083b281c5d07e3d9a17beaa0fc2b94122a4d410eed85f6c3be6080b0ff99bfbaa03f1e8b0ac5877cc3c16175b28775bfbe3d160b6b0fba9cfbc2ee967efb1798b4fa8fdf0ae50b7991ae2b7df0ae50b32829743b5173ef8400830c4a2de0830a1f7c20042d16098b06a58216c2cb60d5b041889884ee660a230bb190ab43b461d813a76909ba83df1f5333569dbbabddf1f5312409b2bceddf1f930fe955bbe2f9a56f2b377d47b4100146ef8b258782c2bb60b53313785d4ae5df1f532701913bc3be61e8b0f2d9dccc19c6174b20ae8308c7af144ef8f258776c855d58ef8ae68253ad1df160b33429520cc1cd50efb9798238ac1df0ae504e299ebc11115f6fa8599bdbe108e0ca719f087f74131208d327998b6442ee661d0a5b7c20043d120acd31c18e8c4867a729d3b10830c42b12394104e49199cfe5a0ca10ec085d449ada0bf2a8b7c5704e485616f86669370cd96652c13737cb4fcee654e6f857285bcc811d566f8600832ec17f608c70ad39bcf42e8247cf3fd585f62c4df1d933be4509be3d1216490b888e50417a21f4d0ba8551be10020a9b0f4d8566caa561df304058782c3d161f8b06a58582c15121d810f4485dc4d55e1648b3d7c7e2c2c9672290ef98782c2bb617533a1492f22c75f0c3d26d78592ce4521e0b37b5536be3d120c3d0b4482a242f6217710b248792c3be60adb1d3182d4c3b7a0d03144457abe1312177b06539ef72ed5f08010f4487a843b0209c124e982f42d55f08010f44827243b62393705e850abe3ea67733299e94b02d95f1e89057287d4c1a2a24810b9287f4c2c920a5d3d6e522be3e9a09511c18820c2c15f0c01051e8355416aa08f506af53cbe2dea702f057a55cbe13a26b4f36978253c2bf24ead055d82fec178a4cc0b197ddab41722087b1f9082ce2da5f0c01051e97d3c925e0d5505aa9e4beb3ba0d5f0afc88bfa925f0bc539e75c4be15ca0c230f9292eb2825f695d061e5f8be180209890469962cced0a0cdd046e85ccc173a0ac90ebd85cec17761fbb0598834c4abb2600aae17c5bd415ea642f04908780cf565642f86009ff3c17b20c610ba05a0bebbc20b93340e5c0be18027bcf051e580be10020ac135d05ff3e147a47cf0b7a82bd417b2163533e7c5e0c16f947cfbdd6828f2f79f15b52f0e56f3e2de24f6ab5e7c2b943ef2408ab9e7dc33cb39d53cf85e69133ac79f5b310552834642b226b8ab6e7c2a6c3d361df3040587e2c17960d4b3bd55673e15ca50cf058f85cfc157e16f30afc82f34c2b22f7f2267829bc3ea608d320569da14127e1f9d046e9b49c2e660adb0f9987a943be608550eed858ec174a25290fe95133e15721ed12ecc962cce2b20d30b867d833ca19f0c2d2ba75833e15ca0abf04e28583abe9f083f045f830b4178a474eaba7c57e4a1662d80a3a7daccc157615f930595ad3e3ea61675292782f4c15ae1f773ea7dd53c111e0ae504e282ffaea9f0bff3f838223aca9f082d05c89599af29f0801056d877cc2b9616ab05e283464154a7a4f1600938c412ca081f21d085e148c9f1ea1052c5e93e3ece0ce70b9d82aec2bf6538aa927c2b94187a1f530fff9ca3c19860ac30b6185d5c11ae157705bb8273c173e1ddf04bf87bfc2e7a09d30fbf85ba4bd1e17790fbc858543c2a081506b79ce3c2e1e798f21c75ce3e1a9a08cd272b826fa871f080106b18796c1ab61df30405857cc18961f6b211e5e63e6de215f30ef98796c1ac60d4d04669a564b4ae09beaf47c2b94ad1e170f04e2857faad1f15ff282385c3a8d1f1e5b06ad877cc101615f32fd55ca3e3ffe68f7047f82bfc1aae0b570f3b825dc159e1e9f04cf87b7c3cfe7b0f057287ffc2dfe16f32f875823e98322888a047dd02c9be57f0f866882982be1f0ae533d98271485b5770f855d95c3e1976670f85fd8569c99ed7b0f857287ffc2ef21f790f0a8205412de0aaf05e29d43aba1f0989067487da41591750f84c4828f4841e08950b4a833a43ed20ac90ebd82dec2ef6173b045d82aec2bf616070583832ec2b4e72d3267b85ff4af5215830b418c4c412721e78a107dcbdc17226bf7064a87a54c81e09cd2a7b5903e14c61ed1051887eec10f60c7b366c85cec11760abb068387a9c3c0e0bfb0bd391b5ce5a65ced0461824e462616bf7bcfb977dc3da20a31053d87aec188e5d50aefbc2c543eca4b8b3e7b5d7de180208d1053c9eb442e8179f784c48234c16760cbb0b9d82aec3f7616070bc385dec19ce0a31056882b24134a08550fb2831e42e660d23045c5cbde3ffe1ebf2515823349a657cf7863d85dec19ce667ca67bc7f64d7860838aa7bc262419766761055d87924b5a168f78b7482f34acee4e772b53929ac2ebe0bbf0bdb8353c113e15bf0b5f87c7c18ae0bc525bb5addebed208d2a5bbc57e4faed737784c4831ec2ef664a8a1bbc25948a817d77857285efc2de669770572915dc138a1e0ea2bbde49c9d4e36f120a55a5de15ca1f790b3787cbcfcee7b5925c55f9de18f65ad11e4882cc29cef17e7253587edaacef1df5325b969dce4ed7a77a249820e2b4ef0ae50beb827143ded7277a03b82b94db9a1e5ea13bc28f416761f3b04dd85cec117615bb0afd8321c130e1da7303b82df43eb27dc30fec581de93ce0a3ca03bdbedcff6f0ae533f9877fadf6f67b7057285ffc138a0c8eb3dbd76dc180209893edb96cdc3c220911283554ede15ca15f704e2830bafb6f4db70572576de15ca55b726dbc343c138a177eaadbd6adc2bee))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17850ad085b948f59b6418469bce041576084706738b0042e660b652ea86e906b96616eeed20de49c7562549ef520dd0c48f9e4fece520c234c16760cbb0b9d82aec2f0e0ce716009cb4384836d173ad39ca7cce0e6dd0ee20c28f417f6570f114096d739883d441057263106ae1ef441855dad10618f6665eea20c7a4c14ca9a80f220f12041a8615d6e220c2a6cf68a1e9afc20c566c3c1676dd2a956610613f20cb8f420c5cec117615fb04d391f3c3fb1b041851e857e42c621fbb063d85cec15761ea705fd9d0c48f9e0899313587f639f03559f214f63e0615765a0b2f576de0610021d81054882a8417a1a7818f538569c3b4e173b055d856ec3f76177b04dd94343970316e9286762e062de262e0f9c0c32eccd3db3818af98582c3be61e0b056d8566ca439838186a1be203fb031fed347b6f6063d1216c90ece859242fba08f12043636063fda4b6efac0d380c756272eeeac0c7a2415ca1f5305c990c2c3fa60865263685c942c921ef12df7829748eda08512ab66c60614261df9354f6460618020a3d06aa82d5415be0bdf0baf9dc7c1abd9e8184f6aea03dd035f5906006ba06167609bb0b9d856ec2bf61da7794065a062b9ae681add997dbb4d031f5306698284ca03a1e64dd40c7d4c1a268a80cd40c21743ae5ea818bfc8354c10266dacc540df1648f65f281851e983b4d3d20838c940c30f419fa08fd058270a063df20aaec140c350df90317ed214f6f2062be6645eee40dc97cb5820a9b0f4d8566c3be6080b0f0587a2c1a96160b12509b9bb89031757056b9c7f3f1030c1d29276e206147a08d305718778c17c617e30ff1858cc2dae08f705e78217c3fbe1eff0bde830cd9e020cbf0bff8350c2fda6b4ee780c2624191e747f05b8953fdba021747046385cec15761e7b0ebd8209c18f60ca75980946fc159217953e706cc06180209890f249affc3b4262b70b1885e541252083cee80c2625c40289010f24a94042bf22581055d855ec144e6bfef280c20749cdda501860082e042bf2258121ec82aec197609470fe39f57c807d890184c4a0404175217a90fee82a9c3d760a7b1adf60406180209890564875ec16f6177b0b9d822ec15760bbb0fdd8349c3e4e097b065d87f74107af20105c0821843b4262b7047a858c413f2547ef900c30041812174104769757bc40309890572823cc192a1e950eca85e542ffe09c53bff85cec3f76164705e387c9c1a620b31315b82ea550020ac905bd822ec12f60c2735ff6a00618020989049485a443b220c290eee85d04fabe1f3b049a822ec11ea097b047683022efff0b3b0f3d87a1c104e43ff25ff9affe95e60c08a5ffc30043f42094525798282287ff08010f44826242e520ba90bd4834c410f60c7b045d82aec150e0bfb297f834842fe20bf1053f8307c17da5de1237782b6c3be615f30f2587604591216490ed882222a5ff0c010ba09d3fce1da160904a285764110974ffa29f83002a9ff1f832bbf87a543b2a1795287f85d1ca2be08c6a87fc3004ae7e7bbf0ba082ceceabe173b064383212aeff0c0104c49c5fc3c92497f057a82184dafe173b0fdd87c9c107a092934bf5b5fe3cf6287f0604823b43fba0aa70f5d829ecd2ff15f90598525feecbe08c6b8bfd85fc2bf251beb0bfc3004131216f5057a82184e4fe173b0f9387f742f5208ed0564830244be60b7ab93fc300413120b3b0ebd85d0415927cdf05108ed42e8ff15f9323f551fe3c1a1790b23fd41fc1676173b0fdd82cc46c7e15910ad7541fe1802763f064a87a543b2a74bf28df91efc2e82603916df51efe7f9a53bebddfc30043f0616f5051082484ceb153bfb01c830041a620b3105108208411ea45bf05d690324178d45bf98e6969a4109a173b0eee8349c2f3951bf8600826242e8e1f47046385cec11760abb0ebd85f1c164e0c7b065382b241a620b313a9d821a414420991041087774175a179cba5fd12fc118e0abb39bb512fe1802733f0ba0909443f76087b0b9d822ec3b760a870442876d415ea15d93f8755cfe18021f83057a85e8418c20d311f7187f62e67f16910598821ec14f608bb0f5d8781c150e08670553964fcc27d453f8b7a824841071593f8ece820d480021ddd0ec6823d2c27f0a6305918321418021621065c856baec7f098905728960415760bfb0b438561c128e08c70fe382f142ffe16f304e291d7c103a73df21ec9f57c807e16910598829ec3d760aa7041e834a41909403f860085d04cfbe0d31059885e843b226bacb3efc29ec3d760aa7041e87674126a3f9ab9efc30043d120989366f90b7c2e8266df0fdd829ec2e761ebb0ebd82a9c15921fdd0b9487d7418d20a7f06a297f44183e2c890b2491bbc2de22ffeb36fc30041a620b313a9d85e842e7608f50f9395fcc126942dfae6f9f37ecfb20988ae6fd13842b5d6cdf86009e6ccc9160d3105989637c146a435eac6fc3004131217413a9d82e843ea208d10b9d82d143bb20ac93c7082eec1a721790a3afc30043f065b5f8b7a82bd43fb208390630824842e81435f841082eb2fabf099d311c5757e5fde08f5041a85e72eabf0989059d832ec2e760abb0fdd85dec1a62589f05985457e2e760abb059d9cddafcbf0c010b7a82bd414425df2bb2fc2aec2bf22580b32fc7b446d360d30bd2fc7a4c9cb95a5f861192a7ad4bf1fed0bf682a3ae4bf411f270189282c4bf0d4d2a2f85e5498be17ed30e55317e157e081d0b075517e2bf2785eb22fc352c5a7e43eebc2fd02b4c9d9585f8fa69407c9e3e616133f795c7ac0bf08d330ac9d69ccf961fdd0ace8c9faef3f479f060e877b42cfd479f855f82fb4127d5b9fbc5e9ae7eadde15cd2ba782654c73f4ead055d832eca53d5d9f8ee28287adb3f1d9526cfcb004d6827eecaacfc57348b3d659fa90f87d4a8b3f09893f4f82aec2ef60ca706738b0043fba7db3240e5fa7e197608c70ad391f3cbfe6481cab4fd3b741071669f85fd8569ce86247cf276e5aa7ee8ba1fd2a54fc22745261729f8bca918f2a53f08c730ac9f8ba853f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ac1054d87a6c2b361df304058782c3f160d4b0b058b2246de2d61167b0b9844143dd61196009dc3c19cde6118572833153fc2552ac308c2b942bca368edd08c2f341a61da11857287ffc2de60d435a0887ba43c2e0c370bc787e3c149e1f4f066787b3c3b9e0bcf0b7482b9413ee09c5060e857e4e53e6932da08c30f43ea690110b7187b8c3ba60bd3056b87ddc127a1f3d056987b4de0224f6d35a77c04615ca0cf90566a67832023c01104e895db4d69dc011eff087ffc161e0d0f57f077f8613a28380cff0c2a2410e275a0d7f0c583c2dd2f7e0c7f0faf84f271f7e18407a5f836fc317192e7685ce32fc30c8f060b87c3c2faefc810b76a6f8377c315f93f8b9817b37c309d1347b7af86131208d352f083474163a1e57053b87d3c19be097f0ebf85dfdebc20d3f06a18343c15ca09c5060e91fbcd1edf5e1f9c082aec194e0c2d0b7485f734bc38e616eb0aab85b3c216e948f076786105ec0e0ccf0d3db43ca60adb0f6d901443be6080b0670af20323c30c3d04e8a7b84157a16bd0f5e85cfd0702170ecf70c2b952dc21dcf0f278350c13ee09c5060e9091b2dc30c3d45708350db5c209bd0fbb93db4fa9ddae1e5708303dd5c30c1d34596ab87c8821796e570e438515c30bcd0572a93842e5e0aa5068c8583c138ad4e10fc1b93845efe6f6f042a82aecbb620bfb0b4390f6484d9d4e1e9b0add8329c309c536f9793862dda4b86d270c28f412b209653aac85a94b5a20abb05fd8561cae1edc410eec87a0c2e0a726ac870c350cd1ee16ed414070386147e0bff0aff82afc2dd209d10547bf6059ec31f8369b0876bd6ec30aa5068caf58410aa0d6504c4820e4b4e215fb0efd82b242e7608bb0ac88201c3c0e16393b3374d862f0e08470b9d82aec16761ea705fd95a7b7ac3096527187758615ca16f30b7b828fc2bae0bff0aff820bc157e4d410bed8202c3fe61e9b2d6085ba552c268f70ff682a3b52c345831250b7204a83e2b310fc885efc2dda095904b29d07ca8e61daf0ebc82a9410c6085534ee979c31cc3167579c082aec18f6177b04238329c18ce15e713a0a718374c30989046982a941a3208555ce0825941aca1639056485ce416720c295fd0876cc150a47cf34568321b38c3a3a104c48215573820d65056482e74185acb810bee878741a620b314250821342b22169174d083344167609bb195f85cec2b761f130b2385d1c3b4e093523e7833d37f430989046983464167217390614876cc150a0c87054385cec11760b3b0efd9fea30f43d32165507ee861a320aa5041c93d842e71eba1868c9e9dce359cba18bbd82aede7020a1ed9d0c2b942de217a515d882223474309891b4d82cc5d3421e291b1f7768615ca17697ad07b68613a26b4f0fff87fb4161df5a184f0a36036b43d1a105e2aaa842bf260b3055d831ec2ef6e9a0dcd0c2b94199a17697ac07a68618020989069882cc42da20cd117df74686167609bb0b9d856ec2bf617470ed382f14147a47cf057a85bd42b6a0b7d0f01857e41071d6a18600834c4166216d106688a1fc2e82173b05108afbb354315bb0ed391f3b55431595455072a8766420ae4c550c2e54aae65d0ed950c28f48f9e16f5057a87f643faa67cec150cb22417da1e4b0ef982b6c2ea60b530f498564c9e91f4a1863d85dec18020989069891fcca9d9c4a1f2e0875cb094309890f8a835946a5254eccc50f2285d642a8a1848fa228391431f8f759062286131208d37590833242c4a092506a4828cdb6421d950bca87e543cbed5210fc196fcc15760c7b0698953b413229a210b9d85d1c2dea17d50feaa8883b64316e90afcbb083d643cb2105ca997cb9643f32124b995bcbe643179532f96cc862ed2ad20e990c2074a0b20a9b0acd877cc3c161f8b0b058eac42d1208712a376b48615ca16f34ee0634863bba1f950aee6d487bb8256f2ea90ee4842b6e0d1f48c0982bc3f2a2cff2d056e486131208d35a1085894124a0ab7062783524146616e90afca0483c243081d33d79e49dd7818121f61087654c1660abb063d8329ca9da0d3104c8a68842e7615fb064385d1db442169d0bea87774109a08f4ed10d81dd44419a21860082cec3d4edc210ba091f3c198e0ba10add87fec3fb1a2218b3d8321c3cce1d71064983213b8430b3b0f539facbd8430bc53fa18df84c1658c2185c89b67ca06db421e210828dd284316e9214f820742bedc4218b74857e4fee60abb04638569c8f9e0a3d0b7a82bd43faa0b7d0bc182f143fb20bfb055d831ec67c21e0d059877f0610021e8939d585a24684a0a88c7e0c30f43c960d4b0ef98202c3cb60adb0f4d82d4c2ea61e1322649823c3b79ebc1840082b94b83a6dcf39d5876049b5e0d690f348b224cd961e4b1c0a877cc78e1ddc185ca9bbcb3b83081d6d207b706ce8247ced6e0c28f4118e15a73a1891f3c2e32341f057a7970614ba1648d2e0cb00419ce0abb79c07e7062de2745cdce0c234c8b5af380cce0cb00419ce0ae764e0c2aec3d7615a775206c7062c1e161d0487647062fae09f75f60bfb042c1d81c186a69382bfd830acd23f76fb062cea08010572830f43ea6429f3c9385874141e1df7048795bb4bfa26d27169f82b6c2db61edb04ed877cc2fe6080b05058322c199615cb0415858ac1a5616ab048d82a6c3bb6090b04458232c13960cab0b0d87e6c13160c6b0fe5830e52a820c73066987a4de682a7410edea7d04448209a305329afa416c63bdf0ae8859443ba21efd0b7e876044a360a710fe067d0610020ae505fba6d042fee08656da0877e4eac2464f3a2e69d06187a163d1be299de4199a0a22eda0c344dab019b4184b2bce0415760ce7160092dc3e6830801061e98584835a585f20979b28413b2616f3b57b550414024f270550ade043c261dfd2e2282f43aa8385410400655063ea61fd30f998284d728185418ec093284d23db941857285b656c8217f7176890c2c3bf2e1410bd282fdc9b3ebe40f0a0c7a2415ca0d150bc2822949b41be4185d29b0a3bc8308010572827c4d05e) (ReplayFast.packedGroup 6 0xd7718eed82f6c2fb61df30bf98202c3f161eab0ff985cac3d361df9282c85ffc2c7e1dff055faab442c3ade710b78859fb06e30ae57b38941641536169b0f4d8266c2b361df30bf98202c14161e0b0fc587eac14361eab06a587cac1836160b068a877e59ce20a2d78b8c20043d12e6116f3885c8412121f710ec0859242d82232cef38c200411124f2d0438906839ce316f105c989983ece317ff0b1f877fc157eaad10b0e830b42cfe16f1685882b9485420a890fc58212c18961df30bf98202c1a5616ab0b0d831ada9620d14fe38c2b94187a1f530ff28b2241ad273dd0f258252c1a96174b282c877cc2fe6080b0f0585ffc2c7e1dff055f822ac3cb60c3b0f5585cac1076aad10b0e830b42cfefdb10b788258d33621dbd4dd8877e4178a266127969d97415321fd30fec9394c2bf60bfb0bdf85cec15760b3b7a5066ec618e29280f5d8c287cbb3ef381055d831ec2ef6084706538319c19ce15e71600a7183fb630c3d0fa98234c2d0a16f144d887e0d936299b10ede87df411fa1f6304d19f85c3fa672a92d3487ccc5d7d99b1861e8240c10a60844e4d8e00c411dd89b18600826246b420ce34e88823bc2f861daf3f3b85efc4722679953c09f85ca9ee0abb21d591f3c2af6670f05c0820d42e2a16091e8e87924408dbab1fe1885a142de288b1215082a243f16084b0625877cc2fe6080b0f25834ac2d561ddb0b0d831adc0620ae50fa9bff442f4a0d154dc8b52c6187a1f5338d0877e484c209031330821c43b7a765d0eea823f4a5961fd2c458ea0c4b79e1f836858c2f15da622c01067382b9c15761ebb0ad393fb4e8619f318f4482b943ea60c715b18822243f16084b0625877cc2fe6080b0f258572c2d560cab0b358586c14760c6b20f7b74c42dca08650fd2a4a043fa61649389785c4c193a6e98ee98d9bbca8c24258f698c300415ca0a3d4620823bc2f4ab631749882aec19760bfb0ad39d0c572631fd90f8c8226481b1e93184c482b9418f6177b05c38211c194e0d310598a78c410e242610ef987ead5c620d14cf18c26256742ae318592821543f52546b05646d8c615ca1f5306388222567421f8b062587c943be6080b0fe985aac18d6765d0572830f42f4ab3a1124082114cdde17250481955b3f8630a1f2ecfbce0415760c7b0bbd8211c19ce0b311600b90c42b221daef218c262415920d6551d082153f0630ae50fa283314143ea5c147306a0c6c3960ae576e8833142de25bcf7fe8b80c611dea031d3c091f3d00630bc546207ff4615ca17a573e88da843cb60d5b0ef98202c189608890438831c484c1e7d1857287d4c1536c4410ef987eac3cb60d15112087acc3fa5cbd18572823cc142a091526a0a36442fb6080b0ff98eac4b83a16e90afc96f3ddba30a1f2ecfb374797428dd1f9c0bd74615760c7b04238329dcba30c670af3a71838ba30abf0b74be7470da2524f2d60857e415361e9b0acd877cc10161e0b0fc58352c2c160bcd05478b2246de20bc553688287db3c20c950f798b00594821f670ed785cec2bf679d8d368c2b94198a8d10c368c2b34dd8208ef0ed782be54a21ead18b74aab46b73ee2d0e568d6accbd5e0abb04638569c8f9e4f2ef168c2afc2bf20bcd6e6887d14c396fc90ee68fb344d4be429ef668d6b0415361e9b0acd877cc10161e0b0fc58352c2c16d8d0e268c2b942ef21f795288823bbb1a315f916c082aec19760bfb5068b5a44151e5d9f1b788b2250121a0d18eca9e7643b5d80d1ad5982aed9e21bf518600a6d4414799f518600bed441479af518572823cc142a4d410bed8202c3fe61dff0bff858fc2dd2cb50fda8cb60415760cbb4da8c2fec118e15a72e1772d46d73e0abf51a882a3b66a30abb065d82fec118e5b5ed1a8cdbc43fda6c4ac1a8c3004147a1fff05a082fa42fd20917051b8313c119e0acf0ae787f3c1082087d692887e0c13120c2f45888253d54a21e1d061685ba42bf20bd90afd877ec17f61ffb0b9d822ec157615bb0ebd87d9c3c8e0c7b06538331c58020d310598ae94419ea09350f068764479c217dcdd28c2624109a16d11d4085f7354a3e79104ca856549d5a236105ec74947c4a294210617789462dda53b70572830bc2de68b113c9399ebc129e161d0afb85d3d05425fd10b749b49d0382f991056d857e43be60d2b7428b8144171de851840085bc4c1de08710638876043bf21f2134177814613121dc52660857ec3bf60bfb0b9d822ec15761d7b0543831ec1a6216d1056485a94cf41e791fdc885e5413e61ef322b97ee462dd2db90ddc8c2eddb72315f96cc866e46bdde248119b86ae461576688b19f062e463ee26d6cf9c8c2cc41a627fa93c459f97bc723369b5ad068e463ffeeda1059f60e465912f990fec8c7ffc167e8b110b7f6764611c60ce304118308ca8798d91857282854d895b591b545954abab2308010b40a2c442f2da59184008260516221db6fcc8c2fb4d5161688ecc8f26442c9e0c2f4588a1c439323f1910527bec43e3230ae55788b7c45ad2217df051f8257c2de60ae50607b3a443ef2086f31e7834bb9d23eae1069782334ca9e0b5eeb48d4f3c131208d33c2f9454c179a6b332c59989a48cba7685066e82374ae5e0abb0b9987e0c2b4e0b9d0fd995a7cccb98291b66ca2443f92315d70b7b857fc17fe165f055f82a3dfe221f832d6082a6c3d36159b0ef98202c3c161f8b06a58582c591236f105e682b94dede0abb065d82fec2b4e569f050f833150123785f46887fc46f0be429edf88d897c853ddf11862a8357d1622163ed788c59d5ee21cf1184638569c9e5df7118600828f52d020d5505aa9677445fdc7118efaa62830e2358ef378f7ec46100215810417a2c452d021e4ed588e2c44105dcb11e288a2c462ceada10f988dfeb530820abb0f0382fec11761dd9043d87e1c14620a79042a674462e96659f0f05820ec9a818d11840087a25f0820a890fb8833c4c685a51185e2b14463ffe16f70aeb82ffc2bfe16ff04e885ba5e2220a8ec488c7b457421f1118ff69ad3c3f06)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf29d79482b9417ae82290b7b6bca75a52740b6b9485f5d4c521ef6eb94ecca54c520c170687b2ca42ddae2290407937cc3e8a1df70f7cb18a39653b8290f878323d7d11b3298eeb877fc2efe17ff0f2fafa242dda0a8f1644ae6842dd215f967146b4a615ca16f30f7b8775c3bfe177f0bff82afc3cbe99290b768587572530a8f6c94f2f442cfd9929dc14a10a5f411a9298fffb44a42dfd89298fff82cfc3fda524ee894c2b942de6740b4a7099ecb82531f532bd5b9624f4be095b0fe985fcc14765a5ee714c2afddee217ff0b0e830b51452b2295d58698a704520ae4e314c2a3d1622afe158e0937ccbbc217f70647a97051fc18a29855f85ffdf061b229ae0e91a3ce83a9d90f114c2b943bfe1f0f4114c2715ca01fc29c5c882b937853ac2905bfaa625d8538b110bbf6b0a7e8528b110f2fa3723e853a9894814832fba8531fff047f82bfc3cfedbc9059f610a62afe0b7f54c46e0a63ffe099f0bcf8297d5711a82986008262418f6177b2eec6c0a618f6177b2868640a615ca08d30fffb6f2415c61e330b6b8275c11ee0af705e78217c3fbe1eff057fbef2419f20ae50bff8323c138aa148fde4c30b42dd2b880ede4c7ffc3b9ab3c90be287a5c196eadc90f4f6cf263ffe83c90f6b833dc18beadc9067f60f263ffeb5c9046b82ddc173e1f7f56e4deecd1f02db88c6e4c775c2deee7f0dae4c2b943ffe15f94ba487de5a3920b5704bb8267c155e096f6dc482aec18f6177b2e87953dce0d9d1c98600826250992fcc90f08824441a221f490bc0829043e2e0b170f189b67c2dd21fbb043d831ec14f6173b045d82aec3d7609fb068387a9c3ece1e4705fd8231cfdda0aa721bb91f3c15ea16f50b8aae5243fb9fcc9fa6485ba519920d370f1b82f15e8827eecc664c2f15cd01f4c984c48234c2c4a1e25069282add94121faec264c77d5d1920997055b87e3d5141e8c98b74ac3258e220d374610878db61930c0104c48784412220d110f8b82c5ced5a1fbb043d831ec2e7608bb055d8341c3d4e1e0705fd91b5b2e930c0104c487ffd5c921e110488834443e920b570bc082905629215950eca85c55c69273d70f1878d263c621fbb043d831ec14f6173b045d82aec3d7609fb0f5387d9c3c8e0bfb046382a9c3fba47cf0ee285bd415eab949851e9addc3f1a15b5049a9f02c15b21e0305ec6c5278292b249055d831ec3c61a1498bb4a1e8382931e310fdd831ec2e760abb0f53abe250891ae498fffbce258c92097704cfb8e43ac9316f105c9b83c4abba58ace324c30041312c78905a487e041292e2490fdb82f142dd240f35924c2fec118e15a75950789263bea16e96a248765458021f67067385cec15760bbb0fdd82cc55b821790da24dc6b42f21d44985e2bbe2590920abb0ad3a11268f9e0a3d04a38231ce86216f50f01824d3909308d30bdd831ec180e09070b938cf84de660b314488858e4f9da0bb32ae885e43df13ab9157c4c28f417f608c70ad391f3c15ea16f50fec830d4cf9dc789d5c4b7825cd021d95656876e2619768388cdc4cb605db829f50d5c4c22dc3f1e091f54c47ce263ffe17e70b4b8355d8e22de093dd998e7b071308c70ad3a26237b130c0104d285644d6c67742d6c4c26ed3542ae80c6c4c7ffc185a1e9edac4c5ded93821f7acac4c5f0caba1e5898eed85f6c3be6080b0f2d87a6ca0b257aaccc4c7ffc185a0cfed4c4e8625a1120d3ec4c4d1f3d7ea216f504ca959bc2c6a699cd0c4efa25a112171ec0c4c2d0dc241fe89b3d5a24437d13fa0905e6bba233d131f836d047ba272912d0890572bab44138af2890f1f85ba42bf2bbe13bcf9b45c853e2c010fc1b682577221dc504f772a262ed2d3214ee07ca262dd215f97a4487e0db41209ef0ee2aee4458021f67067385cec157615fb065da32262b4e569efa44efc44e8166df373f865227891215954f048583b8913160f05e296ecd95a1b8898600828f43ffe0d5505aa8347c15be1edf5844c5ba4f25dd089d704ac4253e12bf090616ac8243beadf08df84ef825be130bc5778467c26173ea608f784e9c251e1215cd4f0463c262b9a5bb37568b3e043f0680d12f5769c2618020989046985894124a0d2506a485ba4185a15f9305982aec2f760c7b0483834c416620cd14a8485e441842082113df87c1411760c870efd87d1c2e761ea73fe765426147a55d9059d826ec2e7615bb0afd85d1c3b4eb7e123e782df43fb21783057a6c426131208d3068e82c742dd20c2d7804b18243bb9be098be6ad483bc1315954f04c2e54a166aa08d704c317c3afe0bc565c07d8262ef60abb6b04c32ec2b4e47cf3387698262dd25b9ee304c7c9d0c1368ad23e77e82615ca16f357a8768262d0ab7f0cd04d54ac2f627b20d504c7e54b415ca098b749d70b1413178532ae82e13641388a1044f74826131208d3068e82c7415be157f05bf85dfc1a7e0b43282c82a6c2d361e9b04cd8566c3be617f304058282c3c161f8b056d87aac1a9617db0f958582c5912d0097804c30b42bf29ff0e804c7d4c2dda161d0fdf85bc41726b5914f98ac6041aa59ff1c69087c9c194e173b055d82ced7ea1b7f1c3f885bb4103ae7f18bff858fc3bfeead0c3f8c5ba42bf208010f4482b952de2f6f1282c82a6c3d36099b0acd877cc10160a0b0f0587e2c3e961fab050d82b6c1a9617db060d8582c5912a1f1067885bc43ee21d810516859243b62552b0b60aa7c4465a0d14d4f8c2b943ea616e504328261499921fd306598354b43e308010f4482b94151208890660876043e428ef10fd28b8c31de3ccf137507dbc62ffe163f0effb26c32de30ae50bd2bf1c521e2ccf177b885bc418e2b3a1044485c943e4a1f8b04258312c3be617f304058792c2d561ddb3bf4832ac18d699b120f785e64aad9ccf18f4482b943ea65059054d85a6c3d361df30bf98202c3f161fab056d87aac1a9617db068a892042e4a1fd3302c8592321e3d77141b8783c6a0b2169b04cd85fcc14161eab0f95877e59ce1ef718bff858fc3bfe0abf0b3f8587555a1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8290b0e85bb42bf20c2d054fada65c1b21f83042182a6c2d361e9b04cd877cc2fe6080b050582b6c3b961eab0bd585f6c3e56fd990efc82f1505b20aef707882e4d1412f9c17e14a9a043fa582d9f9c0909dc15760c7b05989fea42bf61dfb0b9d822ec3d0e27bf0bac98adc3c89a4d98fff87fe56b129f5916448252c1a9617f304058346c3d36e0d90b6f8587582b2a0d8f06cd41656d31a0d98400830f42caa09550fafa2e042ddd9f598400830f43ffebb590b2a825542dbe161d0616b05658cd21f5f0b77b966410ddbb59db4c87e0ca0b20a9b0b4d87a6c1336159b0ef985fcc10160a0b0f0587e2c3f560a1b0f558352c3e560c1b0b05877e512b2c5594620a0664185aee694f44858bb8ab30ae50fff82fbd2ed2096f707885e94145af171068a62567e7020abb60ac87ffc155e92591b4daa0a382b3819946e860566147a08d30ef187f8c2dae08f7042f87f7c191e17ff5b4c87e0c2b5e0d193d3b9b6b38cb31fff5d2c85ba415fdba598fffba9642dd21e7ef52cc7ffd7ad216e904cf6296703320c2d6334bb9a42d5d9259851e82cec1376173b0add857ec3b4e08390fec85c64c4d5ac5985a6b04a398b31fbb43049b363e8b30ae506478343c101e0a0f06078305c2fae0a8f481485bcc2dda1e1d0b0eac7043bee1ef90b74a3e64185afa690fc182f14d9b20b312270834c42b22753b0b9d857ecf6c58f9985e2a06656b120d193a1882aec180e09070423ae984f2722ed148e087e0ca0b20839054d857ec3bf61df30b9d822ec15b61f070543baa03fb330a9b0f4d8266c3be6080b050587b2c11560adb0bed87cad3d0195998afcbc9a3cb330ae50bd285bc51702091b068d82c6c3be617f30f0587e2c3f560b2b0ad5822241a2a7b5d6738686661a2646dce0ccc593d06a181998bcaa6703fd330c3d0ede8f8842b260b6319e88794b9d330b955ac489d03ed3316ed48146da6615ca09c54c8c65a663ffed2990b3abca6575329be104bb6ea663ffeea994df0879dbd533a39168349a3ddbb420c8ef94cc7ffd37c20d56e94cc575c2db216f741a8b94642ffe09d10bbf87bdc2c7e1fff0eff85bfc3cbe16e9061682a3c2bf2ef7175d885a142de261cb4c4cbec6551319899c84ca2265513308ef05e2a5da311330ae5055c85e94178aa098c84cc776cb79e6a1cd04cc3004147abf1975b4ba4c37e331e89057287d4c18e2b3a1044487c942e4a1f8b0fe9877cc3f2609a30f25858ed8941fb19857287f9459120d6939ee8252c1696174b0bf98282c3c161e2b0515820ec1572dd190bdfb59a43b5ddd19861e87d4cb2d608230611876f43fa60c390fcc90d432a33b88954c4794663ffe0b3f06af87cfc1a7e0bb7065fafea332330ae50b79a2c44cf5e79275774a4464197ed068c88cc2b94147a08d34c0c875f43bc60be30ff1878cd664216e90616857e52052161d053fa0a851f8256ed3693b7f0415b616db0ef985fcc10560d2b054d8776c2c7609cb74288307c3b8aac190fb79c9ac130e1587045d82aec3e76b028d60cdaf3de83243ad043d7d0663ea60d310fc8a47a47c42f1e905b187f4c184615af3b5682efb30330c01051ea9fa41aaa0b550baa8347c188216410fde859f57112161d046fa0a851f826d276fe0a070415b616e90ef9834add0a297e98f7787714a281a7e9d0c4858743ea609d10afc85ba4185a9569054fa0a851f8256ed3693b7f0415b616db0ef985fcc10560d2b054d8776c2c7609cb742882bbc3b8af381055d831ec1a621f91332f87ebcd79e91e91f1082d8de3d21fd30611824bced5a089ef8f4c7d4c19a6cc413bb4647a6187a163d40f4830e453d181e9840087d4c3fa61fc3328e82b042c31aee98fa987ffc15fe099f0f6fa8e442bf294e97eb482a6c2d361e9b0ef985fcc10160adb0f158352c185617db0ba982d4c59120a130f0982f143fa64c190f3985a4c13260bef21e4830e5e70215b9055dad10412dd94e98afcbf5a591d20d5b040587b6c2ea60b53061e9b0443c267348e474c30f43ffe0bc56bb48776c3be60adb0ba982d4cdbe61e1306a6876f56b121d9305f7bce0415760c7b332fb4da3aed3e7694bb4fd105ac11e7698600828f43ffe096f1b50835356b12d36975b4c2aec19760bfb0ad39d0c48f9eb930e9b4c7ffc18f60c070483ba6842c72dd68feb4c56557ad3b5892e87775a6cb5a1fff059d826ec2e7615bb0afd8769cc4d9d569866bae6a32ad30ae50b7982714cf5e792747e08b225bf8215f9394f82f156b12c6697734822bcda4e0adb0ef9834add0a28dd10b177f9a7e7020abb063d8211dcba1ee69855283464e8620abb54149fb84cec1d66985c89dab4154a0d19168c719a74f0247cf46207e9a62bf28869394fa80c417eed2690fa29e4e5e4d3f3815ac4bd743a4d31fff2b769b49c15b616db0f6d98f843be617f304058776c14760beb044685b343bead8690f999697cddb20b250efb856441a323d18ec34c7d4c3fa609a305b18208ceed18869857287de540620bf6e834e6f843e7e171f069f85ba4853e0bcd7bd46fea74312f7a906a6820b43c7e9d112701abca3ef5316ed73d48567d37c20b1ef3d4c2b95fb5217790fbc833e5d7526b4f0b8faaea3d7536b4f06af6aea6d69e094f0b749ad3c14de172f51d482f14c79da3a98f4a87654f49e2c00fed4c2b950b521db706af85c7c129e173f0bcbb16a413a216e962e882714e53e6706e2d4ebf858ba185a984e89ad3bf3531e5f62e86e6a6180209890fff8790412821fe10f08824441a221fe70f4b82d5c11ae1ed704ebb42a42ddab8a95754859d537c1aea9857287e5c2c3a1dd70b2b8305c2de609c5369397f45670282a1056d8576c3be61e0b069585aac2c9683910b74858c42bf21fbb063d85cec15760d075654ba144192e1dc558206b2a615ca1f7904f287c5c162e7eed21bb85c54192e167905c982a6484b1b8a986a6ba2a42b9a1f96f454c59d4105a4c53062b622a6179ae0a941e487e5ba153e0a9481487e5bc1538b110eeb682a615cabf290b1fa08a4141d) (ReplayFast.packedGroup 6 0x8785045b8247dc90a080f6bc2ade1716221e5eebc2c2b943cbe16f305a18271537b18785e9c2859d5670aeb853f99bd213d70b8b110b1fa37242dd216ed7ce86ce174b2216f6e9c2c20043d12e98504c087cc411621eb70f0085c043b6ee48505eb82b94f15a16d952c2877cc153650590b7b696161a161f8b7b4c82b94b53a08890bb485f83d30b0ae558c2831542c7e16f371dc6c617b90ace8504afa86242dda160f0b6c82b953d0a16f37cd467a17f3520ae504e2b7f639d0b8a8550c485bb42c3af4594d42af6e42dd2da855d02a7a242bf2ebb0ed42c7d1555099a85857285bcdb251aa85dedca7a24bb3d8a858572a40a42dda0c0f051f827142de60b430b74857e4178aa4d8ee42f921412be0a3f057285bcd2a0af458fa42c2b94147e16f34a828303bc90bf08544426921756220ae5041785bcdc009b8858b3aa40a3b10b177f0b79a4413d10b15d7040bb22162de6bdb8c442c27452109f08584c4823243c2ed568c842c2b95260a16f30f7ba5c142cea082f35a785bb56e0a16f70aeb8797c2efee7f0db82c7ffd12520b0ecb82c7ffc2dfe082f0aeb877fc2deeb3050b76b94642efe161d0b1f85ffc3cbeb928d982e64a4187e9518c982c2b943ffecd050b98829dc3ceead050edb830b4b33aa804d682e2c442dedcd05d28285f9c186e17d70f7ba541615ca09c5747c6941611a61fff5882824cc3d9e08ff448287cfc185a7fb75402624162cea96f94df06c417420aec294882c343d7b72177ed082c2b95f80aa8050fa2bb81413ee09c504177b81615cad2050b749d2dd8c0ae5194588baa642ddaa6058f2fb9fc38c0b16755902858fd740b1e5f057282a3c198a0a1f0bff857e50332cdd0d902ef6e5e8b1d2058fffa8e442cea82055edc82c3b040b1fff0b7f7f0163ffe0d4d6240ae015e80aa3910fe6aa4a43d7df4058616820b5880aea990b76b7c457851c4058f1fa74449c06a0a8dc02c7ffc199eab1106168793b500ba00577fc87f5c3f1e1ecf5588b6be5c00bbdb904fb6801610020c810b4b87d5db5f28b115edc8205bdff3b7f90f5b8347c17bee8f96d7c6dfe610021e89057287ffdddf216ed4b4c9ad3ccf5e98f9747c822c415621e770ebb85c042f12f2390b74821dcaf32572d2b769b49d8ef21fe5056d85b6c3be617f30f358246c11361ddb0b1d828ed53f21df50446830f43ffe789d0b6698ce42d69a9f98bdbab164b4be789d1720b61a41a6a16b50f498328c3ae609370fce85be43da2fe88f77cedbe43aee16f74588a40a531f1b6f9f47c877fdcdf196f98ff687c3bcdf3ecf90b7baebe43dd2161760cc6ebe63cbedaf98fffa93e42dd2163f497c82f3c3fbe96990b76ae20325f315d7051fbf3e4105ef7a973f87f3e62cea082f4a8c85bb52d31ecf98fff835358902b4f905e6879db69f394f90f74b066329f30bcd0fffa93e6199e16df0f6fa8e452d3216757b4c663e74b22e8f98fffb4de418aa09b7048f8337c2dbe15df0fef827442dd2f7790b3a82f34be665bed046682d7c181e15f961207dde612be0c2d791c8303c3ebe0bed55bc71de63bd60beb0ef98202c3bb61edb3de887d4b56f316d90afca6e2549b21dc55d2074de6147a08d30fffa2c45c77216d9653c8570c3b860bc30499834cc2eee08ff0f9f87c3c13a216e90616857e5a2f2087f0b0e969a4136a0b5d0626a34842b8e68fb0b9d87eedad41d17985f6a0a84f24e67af0fa9a3f04adda6d273d0582b6c2db61df30bf9834ac15361ddb04e5ba1443fdeda7934dd87fe4dc52dbb905b7769e62b7e1eaf055283464c65dca79f93c82edd0771f2798fffa49e412ee93b8c93cc3004131293b97a2c85ac43d6209b105a485d2415ee1f8104a4827442dd20c2d0afca40a42dda161d3c9399ebc18ee8fc12b769b49cf41682a105e282b6c2db61df30bf9834ac15361ddb04e5ba1442e6eb7b90fdbabee5acd21e36d7dcc2564b6861e8774208261b6f731f530efa9a6ec3ff28bb90b9d87a1cb6860d376ddcf61a419a60a130611a07a5fd318bb985dd87eec190eb449059864ee77b72fdb8f1dcc56dc17bebdb9050760ee77b72160efedcfd164cf65bdb984008262415ca08d30fff82715b1720d1d058e82ccc3cae1f4f056f879fc12fe0b7f069faa6242dda161d0fdfa0625997279273693b2a85038267af415095bb51f828391056d85b6c3be617f30b74857e410560d2b054d8776c1396e8510ef7964a43b8af381055d831ec180e09070653834c42fba1f910f4aa0ae5b2720c71301785c84c1dd82b9c488858e43cde91e91f1082d8d2b120caee65cc7e0da4121def0ee285ba4185a15f979c082aec18f60caf492c95763b1731fff705c82e7c3bbe1eff0fbf85cfc178a16e90afca2963c1730801061e87ffdac7209e90ef48285c3f1e0a4f066782f3c3c9e0bc5639cb2e042dda161d559c82d3b8e730ae50b3485da50c2215f90616b19a4131dab398f4487d4c178ace9940ccae4e42de20b932c5685aac3d5615ab0ef985fcc3c161f8b056d8252c17b60b1b04448354c2f62092d05098592412da0a5d0fe96e4e72b321d8eec9cc7a243ea6a19906388344c11560cab0555877cc2fe61e0b0f258776c109616db0f0d822241aa608f10f49831b42c921fd3064e832b3ac731fff451c82bfc1aae099f0f6f82cfc2db290290b76857e4178ac659526c628e62db2b238f91cc58752051b2398400b7f642d2e1d970b6b858041602179704e885ba4185a15f94dc485bb42c3a0a5705e2b40e42d36099b0bf98282c3d561f2b0ffca06658cd2b5890efc85c5ddcd28dd16738858bba0735059290e8276c1416170b0bf095c6d8cd21716efecc2b94147a08d34dec875f43c660cbf654485ba4185a15f95c4085bb502b2b6990ee2a7a24183d9bd98b74ba76418020a3d76ec8355416aa17550620859043f7a167d5c44967742ddab6994f44a5fa3dbb3a1890b76ada643f069e890afc82f1549b209ef5cec82aec19760bfb46446e76619ce2c016a7085cbbd3b309890fa98234c2c4a1e2504928347c2e3e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17af6738833bb5c2b8e150b769567b1c2b429f0b0e87fdc193e0bc50afc830b58cd2b58960ac85ebc19de62d167387a85615ca1fff655285bb5082a1617048b828dc189e164f046782b3c2f9ee0c50bbc87de42b1e1e8f0b74a8494185a0bc52660932dc17f61591055d96b43082b0c0104c487ffde7ca09410ff087844122208c905cb82d5c11ae0cd70f6b8275d7352c3c50572858743bae0c170b2b85bcc138a0b43282c85a6c13369a090bf98282c3b961eab0f9585ba4185afd990efc82f1560829ee5064b7cf96180209890fffabb941a8216b104d882d242e9209b704bb82ddc2eee0cf7057bbbb942dd20ae560f285de43ef20d370f1b830b4db3e0bc53f7682aec18f6084706989c6b4154a0d1905438215411760a7937b170797c90a1f830afc82f15d7421e36cf72f59241001eee5dba282edb5dcb0ae50fffb2b9419be0adf0f3f855fc16feef450bbc87de43cde0caf0b7482f154f8aaae58616bf19395cb0c010572828f43ffedb65062a8355416aa17550ecb8347c3dbe1ddf05ef820fc187e0c410b2087ef42cfad7450bbc87de43c2a09e5040a831bc165e16e96f8885874185a163f05078237c3ff20bc5055283464a2821eef05c9abd943bb20839054c87e0ceac1af6584c4857ec3bf60bfb0b9d822ec15761f070543831ecb5a217f93dd087c13b6cb0ae5061e87d4c3ffe95a54ab282b8c2dc61ee30af18317c3e7a0cff6ba285de43ef208f90f0a82794102a176f04d785ba4f29e0d5305ff655963ffece65057f8267c2dbe1fff573282cfc178ac281057287ffc2dfe16f340b287de5fcca096f0557b3164ccbd8165dedc99ecbfccb0ae50fff87de412def6092e876b9962ceafd90e732c2b9534ca091f0fefb5d142ef21f790437834bc2dd20bc5394f98f3bb4cb8b1152886699615cadc65052fb5d142ef21f790fd7824bc2dd2b7850b8f830b4178afc65e62cab624b061dc65fad282b95e8cad7450647b22142ffdf465857285de43ef284657ed2791968f9e0a950ee2b019308cb16e90616828f411a6d0650ef187f8c2b5e1f6f2a7b9702d6051d06585e2b19a4145e819977347019618020a3d53d2953dc16321719581490eac2e820b7d055d87ed4128e08c7049a833d34f4b0c01051e953dd60525831055d821ec17f608bb05ec8781c16b20d5905be85d0499866b63043c8788ca651fda58b9f832fc14de172f683485ba43f060bc541487d697162217ff6268b5d132b4b0a3d046987ffc198609c30ae182f0c1a661f570aef827fc11fe16e9057287c3d6d4a17790fbc82dbc3d5e5743055d832edcd4a1f3f0616960c410f608bb0f039d7436d4be4850fc1a9a95cd4b8b110eff69a9615ca1dff0b7982715b41215f90ff787715f7421eaee552f9c95254a15df04ffa14943e1d92a5c1528337c3afe8525068760a97394a164f0be7a14942bed9ca5c652826dc19ee85250beb632963ffee4a5067f85b7d0a4a67b2f252c5ba5f14a1ed77e928305bf14b0c01051e857e5414a0c5506aa82d541a3e1ddf041f830fd61128b1146e468297710abf25048f87f7d8a49bf25d79282e7c18beb5c50b8f6bc96178ab7250571bf494191db725eba2b97151622c4d0f392c200415ca1fff0b4087f842fce16170b4b8765c3cae0d570fab85b5dae8a17790fbc85c5d710a17976ac8a9443fa4b1fff429283154172e09b70b278247c19be16df0aef87f7da08a17790b74b1496178ac5c4c292c2f1415ca1fff58e285de43ef28125048b828dc189e08cf05678573c3f9ee790d092c253d16220c2ec092c28f411a61fff57e2825f4138615c305e1824cc1a660cd70bbb82ef418fa08ff05b787abcae8616e9055d832ec17f617a77740a90943e7e0c2d34ac960c43f76087b0b9d822ec3af60d070f03bd094192a1e950f3c857642e71f425c2129d5642af209a51f408d243484b0a630b3a8230b084b0989058a85d94ebeec0250b9d87eec2c0ebd890b9c82b242bb20b7b271c822ec160dc02584c4875ec1a0e0ac9271c856442bb2f310d7e2c7ffd8f8a09570b3b82b7c3cfe0b7f5884a9f17d8520d3ee3e2c7ffd0b8af3c5057f82d5c12ee099f0f6f825bd9622d428f9e2c30057e8a0c0141e28250413ae88a8e1e2f82a43f2d83c58600828f5eb8a0d5505aa8347c187eb0890b3ab7c43eb8bd5c55ae2e2c454c09d5c5c81485c7dcb8b0cbf0b74b1716e53ed990c2e2c7ffc11ae0b7705cf8777c3dfe1f7f06b7b2e059622173ed8e2f83157d8a81c506618235c16ee8044c0e2f92143f06dec4df62c55fdde89dec58600abb141a82a0c4d762c2b94147a08d30fffad31412fa0d33066b823fdf4121dff4588827143e7eda090ff7a4b14185ac0c50afcb0b14539a2580c962c5e543f2a0c2d666270b161802f391063d82aec17f608c70fec9d3fc4e01ccc5b134820e41a321eaeda62c2b943ffeb8c505ab85bfc2de68b1104e2b82e3718b98c50eeba9813318b0c01057285bcd162209c505a1ac8e43f2e0941481478316139e8350d062c5dddbe89c0c5860082e5566a2aa08dfa2c3505be8bb745481482edbde8b1fff04ab859dc3cfe0b7f6ba26dd1716221ef6eba2fed1414ee0cdf0ebfbb0a5b10a0ae4fda2c2005568a15810feb8773d4909ab45861e87d4d308a09bd0b7187b8c13c615e3056b87ddc18be083f0f9e87b4d9a8a08bf458882ffb9a8b0ae50b3a82ffc2de6d0890b7685874111e0c7f04e28354c15b61edb0aed877cc10161e0b0af98792c2b9616ab048d8226c18d60d5b0b259e82c59125c1d4cc485ba42bf20bc57d22a0665348a1f8323e78238d4f02176f0ad1ad113f48b729f692287e0d348b8c410bb7b39c4103ef381055d969a58889d245da2282d343b7e75a75ec0bb114103e16f167389e724d05dec45f9c082aec18f6177b0423b90c3688b5a6942228207de7020abb6222c5dedfcd184458b78b39c4d05ede41052c661161002d045064085a05608ae88505726c117162215d6e822c30f53f0a16bd0abb85c3d008bdf850572b22142bfddf85c588857fb3f0b) (ReplayFast.packedGroup 2 0x1f79049b858ddb4ca16e90edba40a4185a1e1d0b0eaab94cf326d9f53c0b9193662b1e890fa987ffdd42a17c5061287a5c196e084f0b0f8787c2d3e1e9f0acf8767c3f3e085f528a82c7d1622165ed28ac59d43feea9150b2f82b942de68915282cab853522b159505caba963122b169b0bf987aac2dd28d890afcbc8e4193e0bc55ac4b19a582b2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f4f066787b3c179eab110f27b5d142ef21f7904c7ae0142dd2a030d84ac20043d120ae50fffacc5413021731062487f9c106e08b70f5b829dc3cee1d77047bb5d142ef2) (ReplayFast.packedGroup 0 0x40082b943ffeb0950ac087ba43c2e0c370bc787e3c149e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 136, 145, 152, 169, 181, 193, 207, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h85, h90, h113, h136, h145, h152, h169, h181, h193, h207, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b68 b72 b76 b84 b90 b96 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
