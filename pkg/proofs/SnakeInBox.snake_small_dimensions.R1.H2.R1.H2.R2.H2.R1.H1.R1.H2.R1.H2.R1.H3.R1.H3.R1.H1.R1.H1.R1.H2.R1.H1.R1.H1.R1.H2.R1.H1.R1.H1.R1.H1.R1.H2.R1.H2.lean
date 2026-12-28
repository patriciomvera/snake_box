import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,true,true),(53,true,false),(44,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(37,true,true),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(53,true,false),(44,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(37,true,true),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 83022725570691))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 9346855575561) (leaf 44531361898505)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279848181778) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 33538124898317)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 65425170161703) (leaf 65425170161687))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 100617327796375)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98530627489893313900199942)))))) (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147913) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 51132727140421)) (.fork (leaf 51132458639373) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 131405666967695))) (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510330785989))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319253) (leaf 134705007206597)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 144476007398866557538582686))) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 16309330147) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 148707174052606756505026764) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856716849) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4211027))) (.fork (leaf 4211031) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4342105) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4473289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14362001475) (.fork (leaf 1794115) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 97) (.fork (leaf 469803011) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 78582687194285503361908741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 118482109704489460334379140) (leaf 8247209713667))) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 18143082831885) (.fork (leaf 18143082815497) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 47832446984199) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 122713866717087114120544390))) (.fork (leaf 31337759301641) (.fork (leaf 2080612379) (leaf 1812094987)))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 14698127515)) (.fork (leaf 12550660251) (.fork (leaf 14698373275) (leaf 88521223397517)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 88521357615255) (leaf 122606352326811))) (.fork (leaf 125736550106432867944038544) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 126945623585576176900653188) (leaf 56628003282983)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 33538661834789) (.fork (leaf 93091568025196665124454420) (leaf 134702322573477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 54431396159491) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 112713432342661) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57729259970569))) (.fork (leaf 57730333810761) (.fork (leaf 99135164195684672269221896) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 123709085556937) (leaf 134705007206611))) (.fork (leaf 134704470204565) (.fork (leaf 52232775721031) (leaf 65427317923927)))) (.fork (.fork (leaf 65426915254343) (.fork (leaf 48934106488855) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038389123694614) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 48934106505241) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 136904298930391) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 140202699514015) (leaf 15504023779))) (.fork (leaf 15504007363) (.fork (leaf 64328477483107) (leaf 146289027247455171178430628)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756504830124) (leaf 62129856897103))) (.fork (leaf 140203773452495) (.fork (leaf 70926084153425) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 139104933028021))) (.fork (leaf 136905641074869) (.fork (leaf 69826975162455) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (leaf 136905775308983) (.fork (leaf 152334099125940578825339064) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 140204578824383)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4309251)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103))) (.fork (leaf 4358441) (.fork (leaf 4358455) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4276563) (leaf 4260183))) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4260191)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4473225))) (.fork (leaf 4473239) (.fork (leaf 4489633) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4456873)) (.fork (leaf 4489663) (.fork (leaf 4522433) (leaf 4456905)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4473301) (.fork (leaf 4489695) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4456953))) (.fork (leaf 4456959) (.fork (leaf 12214951990) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 1532051) (.fork (leaf 14362501206) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 13087703092) (leaf 136351522422836))) (.fork (leaf 13087719478) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 942147) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x17b067b413da01ec1eed0776c0dd835da0aed01760e76e0cec04ed0c76823b003b61f6c0f6d03b686db02db780db075b41ada056c196d825b005b43cda0e6c066dc34d814da026d0e360636c08d810da006d0fd607d6f81eb06eb4175a03ac1dad836b016b4335a09ac01adc3d581d5a06ad0d560556c0558395a0cad02560456f00560f9683cb40e58365b05960196874b41a580a5b864b024b4025a1e2c0e2d818b068b4145a022c1c2df830b010b4105a002c1fcd83f301f34379a0bcc03cdc3b981b9a05cd0ce604e6c03983d9a0ecd03660d66f05660166873341998099b0466006687d341e980e9b86d302d34069a1d4c0d4d815306534129a014c1e4df07260326869341498049b0e260626811341098009b87e303e340f1a1b8c0b8d80e3076341b1a058c198de098c018d0f4683a301a361a8c0a8d014687230323702460446802343e181e1b03860d8682c3406183a1bf834301434321a090c010d0f06c1c180c1a1a0d05060106e1c0c0c0d02068203000361ff40ff503fa86fd02fd780fd077d41bea05f419f5827d007d43dea0ef406f5c35e815ea02f50e7a067ac09e831ea08f5007a0fbaf83dd01dd436ea0b740375875d035d40aea19740975c02e83cea0e75033a0d3ac14e804ea1c75063a023af043a003a87ed41f680f6b0dda05da80ed43b681b6b816d066d4136a01b41eb583ad01ad4356a0ab402b5f872d032d4096a08b400b587cd03cd40e6a1b340b35c06683a6a0d35029a0c9ac1268026a1e35071a031af0d1a051a808d43868186b021a041a800d43fa81fab81f506f5417aa03d41dd583750175433aa09d401d5f0f6a076a81b5435a815ab016a0e6a8335409a811ab803507d541eaa07541b5582d500d543aaa0d540555e1954095500aa87950395606541a55052a809507157062a022a8215400a83f2b07ca03ca86e541728072bfc3b281b2a05950cca04ca806561e940e95034a86a502a57014a0e4a832540928112b004a0f8a83c540e28362bc1628062a1d15068a028ac3228122a01150f0a070ae06141a15050a8085070560c140415040a800507f97c1fc80fca1be505f201f2c3bc81bca05e50cf204f2e01e41ee5077281b906b960ae402e50e7283390139786390239401ca1f640f6581d906d9416ca03641d65c1ac80aca196504b200b2c3cc81cca06650d320532fc04c838ca0c6502320432c00c83f4a0fa503d20dd2e0ba403a50ed283690169619a409a500d287a903a9781a906a94154a02a41ca5832901294114a00a41f25c1e480e4a1b2505920192c3a481a4a05250c920492f8049078941c4a06241a25828900894384a0c240425c1048004a1fc507e203e2c3788178a03c50ee206e2f02e20ce28271403883d8b0762036286b141588058b873103314098a08c400c587d103d140e8a1b440b45fc06883a8a0d4502a20ca28251601441e45072281910691705220122871141888088b0422002287e141f080f0bc3708170a03850ec206c2c0b08330a098500c20f42e0e8406850d4282a100a161c840c850242822100217c3e081e0a07050d820582c06083a0a0d0502820c82e090401050f028381018161a040a050102870103017810102014000a1ff80ff981fe06fe417f203f81df9c1bf00bf219f904fc00fcc3df01df206f90d7c057cfc05f039f20cf9027c0c7cc11f001f21f7907bc03bce1b780b7901bc875e035e60578197904bc805e079e7839e019e434f20a780279871e031e408f208780079c3f701f7207b90ddc05dcc07703b720db902dc0cdcf826e006e43d720eb806b986ae02ae405721cb80cb9c0970117200b90f9c079cc0e7036720b39019c0e9cf069c029c864e4127002730f1c071c818e434701473808e070e4187204380839800e07f641fb207d81bd9ff05ec01ec877641bb00bb219d98276007643db20ed806d9c35b015b202d90e6c066cc09b031b208d9006c0facf07ac03ac86d6416b006b30eac06ac8156432b012b38056079641cb206581a5982960096438b20c580459f042c002c87e641f300f330dcc05cc80e643b301b33816606664133201981e9983a601a6435320a980299e1c980c99024c8226002661f180f19038c86c602c67018c0e8c834640a303233048c008c878641c300c33f0d0c050c8086438301833020c040c800643fd01fd381fa06fa417d203e81de9837a017a433d209e801e9e1ee80ee9037486ba02ba602e81ce90674813a063a70474007487da41ed00ed30db405b480da43ad01ad3e0568196904b4805a079a60e6806690d34829a009a70e340634811a410d000d30fd407d481ea437501753c07503b520da902d40cd4c135003521ea907540354e1aa80aa90154872a032a604a808a9005487ca03ca7f03940d9482ca406503a520d29814a064a4125201281e29c1c500c521a2905140114c38501852042904140014f0fe407e481f243790179301e40ee4837240b9033938272007243d920ec806c986b202b2405921cc80cc9f02640464803243e901e9303a40da482d2406903a938352015243292094801498792039240c921a480a49e02481c49062481120212600481f8907c481e206e2705c401c4876241b100b130cc404c4806243d101d13f03440d4482a2405103913064402448222401103e1383c201c2436120b0803098742034240a1219080909e01081e0907048182068260a0802090e048302010270404000487fc41fe00fe30df805f880fc43be01be3e05f019f104f8807c07bc60ef006f10d7882bc00bc70e780678813c431e011e300780fb883dc40ee036e3c16e006e21d7106b802b8c32e012e201710f380738e06701a710538809c071c60c7004710438801c07ec7f83ec01ec437620bb003b10ed8c1b600b6219b104d800d8e1eb00eb1035886ac02ac602b01cb10658812c022c7802c07cc41e6207301b3182cc00cc43a620d300531c3260126201310f180718c0c6034620a3101180e18f830c010c4106200301fd183f401f4437a20bd003d1c3ba01ba205d10ce804e8c03a03da20ed103680d68f056801688734419a009a30468006887d441ea00ea386d402d4406a21d500d5181540654412a201501e51f83940194434a20a50025187140314408a208500051c3f201f2207910dc805c8c07203b220d9102c80cc8f04c800c887a441d200d230d48054880a443920192381240224401221f100f1181c406c44162203101d11f0688028886444122002230f0807088184434201423808407044182204100811800407f841fc207e01be1e0be003e10ef083780178619e009e100f087b803b8703700d7082b8405c039c3067002708638411c001c3f87d803d840ec21b600b6101b0c3ac01ac205610cb004b0e01601e6107308198069860a6002610e308318011878218001843f420fa007a186e802e8407421da00da1c0b40334209a100d00f50c1d400d421aa105500150f872803284094208a000a187c803c840e421b200b21c06403a420d2102900c90c124002421e2107100310f0d100510808843840184302100410800843f801f8381f006f04178203c01dc1837001704338209c001c1f87b003b040d821ac00ac180b007304198204c008c1c01803e820f4103a00da0c168006821d4106a002a0f0ca004a0805043c801c8303200d208290404803883831001104108200401f8183e001e0437020b800381f0ec006c0816043300130300c00f4083a040d00350382a000a0439020c8004818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa49564c25c4459132c984a982cca45930d7104a94f326100216bd040682a843efa1f091864c2b6c4193094b04954fd2611620b1297a4c2914162537498f90877e24e93179506318238c18761e3b04a58232c1156089b1758858d252930ab306b585dac129608cb061d85eec72613a49858985cca54930ab30f79858542e660ab9045d8252c1ad538498489859ca50930d2b0f9d832ec16120b330b38879c412a53b898559822ac3d56094b0565830ec11761fbb047185ccc63130c630f79859ca7d1308e31e2885cca6d1316710ba449a263d0a167304898791265133c0105da48a2618f209149e44c7e24172a1f550ba4830a42be528898b5e82ccc10860bf9138485baa6e131e4b1384c252c5c113b098b5e82acc1bc61e0f0b998e2c41176250984a58792a721339b10b844a4265d621f089884c36a42c69210986c0829c42e912e098b5e830ec117608e31504c360c166532098b5e82acc7fe208e306c185e8c70130b330b39822ec4013094b04dd4ffc615660c3b0b1d8252c3e9609bb055d859cc2f260b3296f8c26a42ff135f185598792c2e96094b0fa5830ec11760bbb047189bc616663af18b05859ca55e30ab315b88252c115609bb1758859cc3e1228f1859587cac3e960acb0b1d87aec4ee308e30b0582cca56e30ab30495830ec11761f090471895c616662eb10b0587aac2ce60acb0fdd4b9c65e020853066c499c64a620ab29d38c344c15612a71861d8238a64e30ab30f09859cc58e3179506318238c2ff20c3b1838c252c2dd5207186dd859ca7f6316bd0559822ac15561eab04a587d2c15960c3b045d87b6c3f7634309cd8cc4c43f4631b1859587d2c2c7608e29758c7e242ed20d690ba44eac63f120ab30414830a42c6a17950b398784c2be538b18400859843ec20d809058c5af415661e4b0ba58332c12961f4b0565830ec11760bbb06ed8d0c24a631e131c98c238c52630c630b394c4c62d7a0ab3049582cac3e56094b0fa582b2c15b609bb0b1d87aec68631f7d047185ccc18c630318f09859ca40631f4b0f6d4ff463d7a1f0319684df4610021fa104b08360257a308e906d682b843e120d8d0b958232c1b3539d18474836b415c23ad10f714fb4611d20dad057085b8c75a31f091568cd1442c7532d186418302a45a30d390402879e43d7134d18bcc82e64152938d18f5e832e412860d389068c20042e961e6b17d0836024ea30dad0570891447f220d8c91a8c7c6c7aa31f4b055d4b5461b5a25509aa8c2b6c3ef925519b9088a846342315185e5830ac12960acb04dd824ec42c13a518fbe8a94612960ada9928c5e542ce5225184718f14643220aba9628c314c3ef934518fa582caa48a308e90570836b42fa1305197c882caa40a308cb04b54fe4613362f918fa587f2a6f23094b045d49e4611763b9184a58206a57230c6d05b64ce462ef60b0705e44f646157a095d17484d6462ef60a0692c8c26347323163b0fa58266a63230c3d0f34486463e96163a9f48cb50417912e91841e833ca6d2308490baa85acc160e0d27047387c5c56220bc9065e859a4147a0bb50405833ca7e23177b069382ed26e23098b067949c462ef608e69d88c28f419e52b11847387c5c78020abc9e88c7ccc2c860cb29a88c5dec1b8d2511856287b1c1b8e1e7b0bbd8291c168e09b905bc4984610021f8906c085d2411420b690be84b0463f120a290b14857ca702316f306664a0463cea08cc9808c20043f120a110b08837426fc32d21055949f863f120ab30b3987eec15961eab16f0c5a442e9135e18f6d87d2c177539e1842485d542d660907054382c5c74c136e1993085d524dc31e7b0bb34eb86180217671960879ec3dc20be11dd04d38615e60cf29270c5af415661e4b13b088a8241c316bd0559822ac6e42276184a587c8c5b012b618f5e8780c2e060cb29eb0c5e543bf12d61854d85a6c4ac3094b05a5830ec1b76216194e08ce827cc316bd0fbe85834438216da9d30c2f2419e632618b78835543cd13c6184008d0043f1134618fa585d2a48c3080106308cd0250c32bc104594c186196e33a09030c212c3dc53fa185f0859025f430c590b1c4de861af609c693d0c79ec7743167b0b204ae862dba1fa899d0c5af415660ce30f918e0826b431f8b0b39496862d7a0ab30f918d482634308010fc48c2841b020a51063085f4478421f690ba448a8615661e4b0ba58252c3e960c3b05dd8b48261431f8905b08d0845e433c210ba44dc86156608ab0f558252c15960c3b0fdd8b486538238209a90c7e8c3ef925218fc48277c2e9129218fc487ffc15be17489f10c30f417912e2195e082ce26c4308490baa82ba43dd20bc89910c7e247b820ab29e10c2da43ca217d09a10c7da43e221fd09c10ce7042ce5282184038281c3cf6177b058b8239c4f833c01065e4ef0611261dfc95e0c7af43c460c230efe4f70618e6174896e0c7e2415660d490b394e7063f161ee294e0c5e2c18c616e290e0c2d2c2d353ec185c485e2413e226c185d88590275830a5d0bd682af265831ebd0bb38239c3cf6177b0b3d82b9c140e1f870efe85e2418463e41045c49d063cea0d8c9da0c2d841aea0d8c99a0c2d841b01234185a5828ea7a830ab90efc4b5063cf609069aa0c7df41b020ddb05658332a6283094b045d82cca7c830c010f5e85f64128616410410832e264831729055e48906144608b89e20c79ec2ef6167b05038590413e20b889820c3004140e1f871dc085e2410420d389dc0c300416f60a070b2087bc417112d81861d8338a6b030b03069c4960618ca1fc30f1c4a606182a09a50b1a4860618020b7b050382e242f121ef11540c36c42c813281842485e1c108e1e7b047d8241c2c0e0bc9057882e2241030d050afc4fc062f2a2f01863187fe26e0316150b3c49c0618021ebd05bd87e1c158e0dc70b73834e4197209430efe8240c158a08c506d8836144c030dd90b204e8063d2a08d50f428291244030b050fdc4f0062eaa30010b594d0061b0217490ba587d2c1555300186258292c19e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f090444890d42e621f310fe4820a46eb23d550fd18dc241b020ca10b908b82411c6094b051d858ec2dd60b4b0fa582fe43f5620d1044c8f752486b080105598b55443aa390513a4859cc752a1e13130287d0415823d951eeac35ac15b60ab912d08e7562cf208e318eac8d0419d521d5840087e242d7a1f5515248ee24641235f114a485d2449320ab904d4859c43ce20d8105dc85b046c3221290fbe8238c64520ada99aac31142e6523558b90836027aab20951f7c4b55610021f890b5e8be54771217490538826a42ce21e7116388915412961e4b14ca83604137a16c1158c49156156608bb170482ccc2e661ef317f44be561566390513a4859cc752a1e1314ca8f65612960b1b1704858d4172a272894cac7e24115616eb056d85d244b420b9516f84ea562e6608bb065d82aec12960b4b0fa5822ac18f61f1b1e44858d2412b08010b5e82acc2e021f01170a87c8c2f6608e3061d858ec12961f4b0b9d82cac15761f09156482cca5c2b08010b5e87df473620adb0b6d87c2412960b4b0650835c412e21721045d87bac3e763f0119644df96100216bd103287ed47dca3ef90bf487fa42cae09cf0b9787cbc728a2b4515724fb9610021f890b5e82acc190228049572c20042d7a1fff1f7c82fa43fd21fb70f17834bc2e5e16af106285a542f2a17550559826b43dc60c3b0b1d8252c3e9609bb059582aec2ce608890b998244c1662161304678359467893265855985ccc11760cbb1a32c252c169609bb063d857cc2ce52065840087e242eaa16bd0fff8881413020be90bf487fa418ae16570fdb8273c3c5e0d2f0b9787cbc2d5e394515a2883142d2a17950f4a82b3c464a094b0495823ac117608890b9982cc43e621fc90b098233c44020d6512e248c963f120ab305cd826ec2ce63a250b99832ec44520b4b0614831ec2be526259f6285d52744b175505598584c2de609130467859945f8a0889059587d2c2c763fc584d687b8a5f8b1f89059887f24678a3cc504714cf162eaa0a3b05a5833ac10f225c586a783454150a0c9905628fb163d8e09c70f3d835ec120e0b1704938d88465113cc5853182934135a1ee3051d82d2c14b60acc9062c58d43e361f4b055d85ccc135a383895a2c7e2415661f550414878541112218504954e5163f1234450b99822ec3d76094b0565822ac2dd61f2b0ba487c24172a09a90afc4d1163f120ab31ac28222412560b2b04a587d2c115616eb04dd87c6c2e920b950efc8c6242c693585855989814760a1f55134288616129616eb04dd8a4c43bf126858fc482acc12560c3b0f848dc142ce60dbb0fdd82d2c15961eeb0f55857e4135217489b82c318c11c527058605833ca760b0ab31c82859cc2f2a0c630b1a877e460e20b1a9c82c7e2413761fbb04a582b2c16361eab1abc4981615661ef3048989de415612205840087e242d7a0ab310fc82a04500b16110f0882cdc14921f7d1cd88b1c415b61edb04448252c3e960a2b045d82eec2e661673048982ac243f33cf91f7cc20042d7a0ab306c08792c4162094b0f918a9c279f308010b5e831d43e7e09ad1cbc4a3e62e361f1b05a587d2c16760b2b1d1c49de63f120a2b0b158252c169608ab0b8d8d5e62e920b950b1a4e5e642f229c894bcc7d2c2c761ee290bcc7e24156632391b9c8dee41296092b061d822ec3e1229c10599859cc3f760acb0f5585d242ce22fb98f388bfa26f731f890559822ac10d616eb04dd85d242ce60b9506318a7041476163b0f1d82d2c3e9608cb0f0d82cac3cd60abb044d87c2411120b330b1a826a45ce20c450bfc878e4177209149b9cc7e241566363904a5826ec2ce6179514e0858ec3c761f4b046582cac113608890414858d26c73092b069d8e8e611121f3105894c8e6156616f30f71828ec16960a5b0ba64e0e647b21ee3181cc7e242c76093b0fa582b2c16560c2b044487f243fa123d98fc48fb6453820c3b049d8252c159608ab06158bc827db31f8905598c364129608ab04dd85d242ce60b951e1087bcc1056163504658226a61b30c3b0f7148366100224e106c04bd663f5a0a3e9bacc5af4137a0dbd05de85ef43f7a2829189887c2411122b991af4820043f120d0106b8825c4493208291fcc85ccc11760cbb055d8252c16961f4b04dd831ec3e363ab09fccc784c79d2274917f482cca7733098506524ae662d7a0ab30401897242e6608bb065d82aec12960b4b0fa5826ec2c560c7b0f8d858ec756208e30631859cc1a9a312905584926610020d01053889ca26133167b05bd879ec2ef617670f8b89f0276330ab910404ac6610021f89189887c2411121731056089ca4172a09a90b38879c46c312e199004859ca6c332ee90f098f3a416662fe906318238c1876163b04a587d2c10d616eb0f35878e45ce12fe98559859cc12a60dbb05a587cea67d316410efe834341446084c9af4c9aa445d125e9848382c1c3cf6177b05338319c57212ee9840085ccc61d21ebb056082b2c7a5122e984e68dda279d308bb055d8252c3e9609bb0b1d899c261d317330b01832ec16960bda9bb4c20043f120ab30fff823a450d20ae50b72859241b661635058d85c6c3e36094b05a587d2c3c960b9b052d8236c16560d810526822243e820c5d05664a1a610021f891898882c43e12088906c087d042e62272904d48274417961fcb06158252c3e960acb04dd82aec127626710b9949aa610021f890508858443c220b4904748274417961fcb04a587d2c13760abb193885cca6e530acb049d49ca63f123fb10ba44aca63d5a332986c688ca673221ee29e94c7cac11112d2985a58296a6a53088d0ff6494a6145608bb1d3885cca62530c150af9484a615660c6312d08d8a66bc216729314c5bac15b625a10bfc4c8a612960c3a9114c22ec3d76094b0565822ac3e562bc89414c20043f1216810618828c41a92080f0f078e42257932eb104444cf26100216c106608222460a21fd092e4c5af4100629c98b998c72678a21ee290e4c2ccc148608bb04a585f6a4d931e990b104eb262e8a) (ReplayFast.packedGroup 6 0xd2699c1c2acc2c6a375d0efc4b60e6906358386008f004162e1f170f3d85dec100e0b7b064e89a0e17123a838bc4833c44d813283860082e242f120cf115404d20e3f1208490baa832743dc60c3b0b1d878ec12961f4b0465822ac13760abb044d85d24681a2c03046785ec42f120a070bbd8349c54060bb50b348b7f2540717550bf28345469fa0d4e9601c2acc3f4a08150b9982ccc2c6a09130485859ca5ffb0c711bfec5bc415e20a2f15fec2b3c6d7a165313c8858925bfb08490baa85acc18d20d5505c48201c140e1e7b0bbd82c5c11ce0cf30b2e822f245fb36bd0b298e3b4117534fd8fc4830ec1476094b05a5822ac19d617490548888024efb099b06c64edf61b061f7c95bec200411760abb0b5d8252c3e9608cb16de4e5f610020c3b0b1d824ec12961f4b05658792c1156099b06158a6f244fb16731af087df258fb1f1906a24d1f6461a1e4a923ec7fd41319387d8568879a250fb1ebd0578832943e4a1f4304e94def611760abb04a587d2c15b609bb0b1d8aeb25b7b1e4b045587f2c1b3629bd86c089184681a098d045085f426d7b0ba50b2982cca757b0ce7057d82c9a657b38d1065c85de43c061dfc9a5ec30043d7a0b990510877f4417b1ebd0bc68790c1899373d9aee830024e7b1f890559822ec1576094b0fa5822ac1ad616eb04dd87c6c681a1749055c8a6043ca21673063185fe2547b08490b3d82dec3cf6177b040385d9c160e1789127682af2407b088306d14ff762f12359115884df76100e0a071410879ec2ef60b1717764f7762eaa0a8506374d7761782082105bc4e776109216b305bd8c2642ef617dd058387c5c56222b0d05e44cb76569a0800916ec200411c225ec966ec2ccc1176094b04f58206c2d0a0c24906ec5f0c4aa13f5d86b585bac7631375d8631878542ce53b5d8fc482acc15ca084b0b1a4f57610920b7b0bbd82c1c3e2e21ed05e44c57616e216531f2ec7c2469ea0b329b2ec200410c20d6106c04a9765a5a0c5a992ec201c140e1e070f3d85dec15f60ae7058b8239c1a2e356c9fcec20043f121e4b04558ee76615a0d8095cecdab44aa1339d8f48829e2473b0d950b394f676114e0ca70553879ec2ef608fb057382c5c11ce09171ab64da762ce2099504124ea761b5a0a3e954ec22ac1556094b0fa5859ac3db62e6d0f1c4e2763fa20a9114d64c2762f0e1f870423879ec2ef608fb058b8239c5622091714764f4762d7a0ab30bfe82b8c18c60a630b398293413e6174c970ec2f2c1056094b0465826ec113620cd0b1a4f07610020d81046c890761a96381d85a5831aa503b3af10b714c076100220ad0fe8832441b0227ed8f2585d2c12961f4b061d8f7b6177639cc96f6c81443c7135ed84a58c7b24bdb1e6106c04e7b63c96094b0b654c7b61156174890f6c5acc61322eed98668ac426ddb08490b3d82dec3cf6177b040382c1c562217891276c5ca4179138ed9dc88309251db244d065e4c3b63c96174b04a587d2c12560aab14844edb613d6081b0b428209246db0d851eb6c79ec198d2d6d8504828926adb1ebd0b4e82af4197a244d10b6c208c2c461dfc9736c5af43d862dcc9336c7e2415b61edb04a587d2c12560aab19d64d1b61596246d86ed87df270db0adb0f6d8252c3e960c3b05dd8df826f5b16bd055987c8c15c52bad9b568e732675b17491758879c43e112dad84b589d343e1125ad864285bba735b352d1b564a6b62fa21fd11e108294411223c609b56c5af41b8616c30fbe4aab6100216bd05f487fa4595b0d4f1a56c7a443fa20c79191685f2a615b0c510ba4482b617960c2b04a582b2c1376093b1ce64acb618021ebd060c828641a712d2d84a5822aa6a5b0adb0f6d8376c12961f4b056582f2c15560ccb18d0498b6150a17549d16cba4411792a2d9a3082eea645b0b4b0675488b617961fd09e16cc8a411552c2d8f5e85acc2ea608d30679877f43e2e3fcd8bbd85b9a5f9b16b30b3d82dec3cf6177b054b87c5c4e093dcd85ee822f25b9b0bc30fbe4d7362c82179905624e736419a1ee294e6c5dec3e2d31cd858b833ca439b1f0f0f5885e24699a37a106034eb36133a169d0bc74cb363e2e0cf304738d9d2599b174b06c04d33618021ebd060c878643e8930cd85ae8ba42419b0ab30bc58d6825e9b094b053d4dd3614e20d8093a6c232c2e553b4d8ef982b12569b176105308fbe46e120d8096a6cf5442e65354d8baa85acc120e1f070f3d82bec3c4e1767064b82ed4197a17151926c5f7419e5224d8bc482e243d62330c9a26cf6441979244d8b59832cc11660bf31026c2a2c19e53f8d8fa582aec1665378d8fff830ec1476094b05a582e6c3f560ceb052d8236c149a0ccd04668a04412ea0c5d044c8dc024d1b09bb0b3c8252c11d5328d8600825ec138e16410be082f043e89388d8be38305c3e4a0ca505ec8274a5e1b0849058387a1c63220bc89586c2d7419e5330d857882f22461b32290f714f43618021ebd05b182dec140e1f8706e38279c2c821e9906d8832e471a20d390b4482c8c164a090306624d0363f121f6905b485d22501b0c3d065e4c0362ef621809006c201c3cf60bc697fac300465020b89069c8201c3d3227a091faca08417113df584008dd242ff135f58b5e82acc3e4608e294fac28ec16960a5b046d831742d9936f58f1c87d2c3cd53af59c68877f255eb1fad0baf4cbd610021f0904448ab2472e934f58f5d82b2c3e5538f5842482dec6132177b061e82c1c562227758f2e82f2276eb090d0efe4add64b221ee299bac252c125608889ebac32e471a235758491877f24aeb09ad0b714e5d67e920d8094bac23a44ce931758511877f242eb1fdd05e44f9d65622351105624d9d6107a0cbc933ac20042d7a34750f0085c043f7a167d1bf24d1d62d7a0ab3115a8a6d4616a1f230651836f410fa08e31eaa830ec2c76094b0fa582cac3e1208890b988a652536b08010fc4858443c220a0106808dd646fca1fa311288a222456b08010b5e87ed412021f010bde829f4440930b5840087e247362))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169304624d36e2eaa1ebd05da898943c4e0d270f3d85dec198e0ae70fc3834e471a20cb90b6c877f41b0a090304624e56e156608cf11d182474145e315d1a2d85ccc16661f930b398816c13760c4519ba4d16e3f1208bb11148252c3e6231ec902dc2acc2ce609bb06dd8252c16960b1b068d821542c693d9b8f5e8241c1a0e0b070f3d835ec2ef617870fa385f1c158e16e7069c826142d321e790452877f41a860c04924dc21242eaa0ab30b5985aa4179235c3048387c1c2e9e1e7b057d8789c192e341b05da8d2b41a9e0d15044a8233c19e623a30505859cc123a09bb05178252c3ce2092b0f844d06e2eaa16b304aa8315419e60acf0579859c45b6537eb8f5e87e1c2dce3d7495f5cd5d4197133eb864c8caf247d70d6306794f7ae3e3a24a296f5c36b43e3a082e92f5c362c19e539eb9a2685aca53d7262b1bb58c98c3e0a09ad13754dbae112a0cf29375c5d5479d60c851a758d70c2e9d3ceb96518327465a534eb8fc485d54150a0d4f18e185d24142a34fd0f714ddae109217a10f8289cac17c2202b0b3d82dec3cf6177b04fd8251c3c4e176705838591c3e2e0bc91e0085aa45ffa0c9d16354f1ae193217789635c5d544156306b0f2a8a1ae15a22f0c9835c7e24109217550b59826e4638617491a068faac555a0bb50b3483554117a0cf304ae87fcc17221f789f55c5d54156616b30fb48aab4112a0d1506798233c141623a30b39826ec129616911116482ae2eaa22cb054287da45959272b860082124195a2ff31a85859042cf60b7b0f3d85dec2ece0b070f8b82f24780232cb1406498ae10921f490be489f2c78020b170f8b879ec2ef6080705bd8df2c40570c0105f087b842c8137cb864e8ab8a4f971f890baa8e32c120a21cb1665832b473961e9d1bf94e72e2d6636ed1bee8ab8a43970c011165832b45fe6350b0b208f57465971e9d125148b2e3f1217551665c32142e9e35c31dc54e32e5716174f06828b28c193a0c010b598852c195a2ff31a858590416f6250b184c85dec1316294b8f8b8c52e561a2b1090a5c3004109217550b5982f843dc216410b3d82dec3cf6177b0f1385d9c3e2e2f8b05da832a4192a3a2c97c5c7e242d2a25c31dc5cc70c2e912b8b94858962c193a09ad0f8289cca6b170a990b204962e3e0a0c9d06008dc2c17c21ee10b20859ec12f60b7b0fbd879ec1af6177b047d8201c3c4e17670be387c5c2d8e09890f588e8ca6e170c0106568bfcc6a1616411cee8942c5a1729e305174d42e13c237f29285c2124681617549485c30041092175506388d38c6ee60a890f8288fcc195a27f317f9859046817167b05bd879ec2ef61e2715888ffce19520bb497f9c5f846fe70dad041749fce180229e305178e7747f4123f3860085d542d660be10b20859ec12f60b7b0f3d835ec2ef61e270bb387fec3e8e16470f8b893cc12aa34e116d9493ce109217550b5982ed419520c950f8a8e1ca6ee70c9d13d9826b43e0a08490baa85acc796608cf11d18b6cc176a0b290654832543e2a178904038281c3cf6177b0bfd8291c2e8e0b1704738e1ce3d720cf31f69822f43d161ff10b6c830124f671e270693879ec2ef6167b05038ab8a5b671755055985a5418aa0acf12e98209412960c1b061d822ec169616e30599836ec75e13cb38baa85acc3d620b150bc48201c140e1e7b0bbd82c5c1a4e2e329399c5d542d660b8904038281c3cf6177b066382f1c162e0d2704738e8cc162a2e3385da8af4c12aa34e09d19c21242eaa16b304678261447462bd30f1a832a4192a3ed3045e833cc145e0a8b16c983294159d2bd38baa82ed42d2a0c5505678d74e461a25d385598206c13760c2510e9c214c2ce53ed3842485d542d660ca9064a8c934117932d3842485d54156616b316098a24c119e23a3174982e24100e0a070f3d85dec120e0a87066382f1c102e0b17047382f24130a16a90f2a8be4c145e1fdd045e879a42cba085106798282c2ce609bb0fdd8252c15960bcb0f558d0344fc20bd097c9c2acc15da2d9305678329450fa0b9305058e0225b270ab30b298daf41176094b040d826ec473a0c249749c300410920c711a718dff4179209070583879ec2ef6080705bd8ee8a51270c0104248944c18e234e31bfe82f24120e0b070f3d85dec100e0b7b154085e224a2708490baa82e24100e0a070f3d85dec120e0d2705e485aa43caa0bb5150187b8a582708490baa87e94174a08cf056785b6460820c55194085dec160e164704638349c17920bb5057888b443ea22ff494f1c5d542d2a0c55117e82b3a5dc717550fd28233c162a35629571c3004171217891a7185ac42c8134e38f788e18a49c709b10bc44e38e180216b30b8e8e7742c8216b10bc48ff74100e282105ae879ec2fba31cc96b1c3344174135638baa82e94159e0c5505da8349c2ef60a0710c087a746d453a638f1385aa47d21326384248f004192e0afb0f838d60c179138638567827c4174a0a2f063887bc457f937a385da85c5419e53ba38b2082ec42f1133a3862a82b3a4747091314518e68c2e6535a38b998251473470cbb05a587faa63470c010f5085a843c092ea38b50820126d471fa505d28233c159e1eb11e8687bc42d112ca38ba7826b47a4524a38f56820ba7147094b0bf54a28e3f4a0913060a859127e470ab3065587aac16960acb0f7587eec464733c30b394f48e3f12084905598870c6b861ee3061d828ec12960b4b045585bac13761feb0ba485f2417920b070bbd8cf0c2ce61e151a7e8353c778623c304678244c2c893bc38fd288f0c119d33c386318f58247871755068a832644e0135c385ca8970e3ca215f9118685baa6387230d04554870e180208490b5487d245b06081d14618f004162e1f170f3d85dec100e0b7b13414a30e3f120ab30f71830ec14761e3b04a582d2c119608ab0b75826ec3fd6089b0ba48d034748608cf0fd2820542c8a338304898c9427487175515018fe0c41023383042882e94159e0a550578886042ef62f0c9fc1c5d542d2a1e9505da82b3c601a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26bb0bd08c0bc455e32af0bf2896bc166608530fc982b3c145e0c5505da8789c3cf60907054382f243be21fdd1c3e496be3f1208490baa822ec4452094b0414822ac506e17491d3182ed2655f2deb199748abe1566167304dd836ec3f76094b05a582b2c125608bb060d87aac2e660b3317588d9da665f0ab315178bac46e6e094b04dd859cc516e16350f8d8226c3e9608cb055d878ec6c0d2a2f8559822ac3d56094b0565830ec11761fbb137885b8a605f1755055987acc474608cf1ef58a43c61b2094b04558246c5d623d4f043c8353c1a2a0c991d6785ccc6b1e2625048e8b42a759f1f890baa82aec3d7622290fa582b2c16621f1b0f95858d43e12169506d482ed44c4a08550f1387d142d8a236c9ea7c7e2411d60ceb04a582d2c12360d2b0b8d832ec3e121635128782cca749f0ab3108787acc474608cf19478da442ef60dc704d68a43c61b21ee304a5858ec11561f4b1b538bac4157617a10b998d63e2eaa16130f718d8ec2c760d4f0fa58345419320b2b056282cc41111328f86568a43c51ce17a1186c8252c11562eb10fc48246c63920b330f71858ec3c761f4b046582cac11361f090b1a8943e2f8a0da9042a4a43e15661ef314e44843e3f1208490baa82acc6f6e17e506ea87d5444ee0cad1d7b8252c115609bb141b859cc176a1e270f3d8241c179216a90ba482854102a082906a78233c407617a10444888a416560b330fa58582c2c7616e29d7bc7e24109217550559824ac187608bb0b7185ccc1666160b0b39836ec3f760b4b05658306c3d5636770bd08bcec176a1e270f3d8241c179216a90ba482854102a3fc69b3bc7e246c721f090ba48da745f71227799438252c2c3608bb0b99826b46d4e2cc70bd08c91c6c7209149bdbcff5c11d21f89042485d541566213706568839c2f42373704a5822ac137628370b3982ed43c4e1e7b048382f242d521749145b858d43e3628f916a64a2de1566090b058582ccc78a216e29b9bc7e241566092b058d830ec11761f090b1a85b8c16660da90be28582c40b521378fc482acc606e328704a5824ac163608bb0f84858d416660da90be28242c40b52837944385d52606f17a104d68da9a7faf08490baa82acc2d661e35194b8da442ef60ac70fe38be5c5d623b5704a5826ec2ce60a0b1c6b8233c2e2a0cf3058b8325c3cf60afb0bb387c1c7c420cbc9c6bc7e2410923de70b2e82af42ece1e7b04838eb9a76af1f890559823ac2fd60b1b045d858d41666090b05c9859cc1b760b4b060d8d15c119e0985052287cc42e923c579b4e8a5ec159d34578baa8345410f20d4e942bc7e246c721f0906d485d225f2f08490559822ac3d56094b0565822ec3f760b330b3982e4c10a61f930567828bc2db208a50b52826143be2354d05e44ca5e15660cad12bd8233c662e2eb106b488dec11561eab1a2d8252c15960b33061d87eec503933178fc4821242eaa0ab31b1d8353c112a3de704a5824ac2fd60b1b061d829142c6a16e30f9882c2c2ce60dbb0fdd82d2c15960c1b0f5585d242d52369d06d482f24159e1f090b6c85e847b353de78fc482124156616b30455826ec2ce60a0b06798325c15f61f071d73c2f242d5217490f98829143fd60b4b0b8d832ec580528e791d1882ec119d20e7905d8bd9a7ecf089b0b1a4bd9e156608cf16b38252c187608bb18d3895c42dc52d678baa82acc115609bb0b398282c710e0c010fc4821242d661e27049382c9c3cf60d7b057d8241c10ce0b1705fd8599c19ce0bc9067985aa42cba1749045e87cc43fba35a306368584c3eda0b6d0610821c2634f1f89042485d547a4e0ab29b53c7e241092175505598da442ef60b7b0fc382b1c194e16e716838d91c484e363b06a7880ec119e23a311bd8ca1c12963d278bf582c6c11760a450b1a82ccc3e621695048582ed42ce61e270fdd879ec159609070f5582f242d5217489213c37543eaa37c711d1858547f8f08cf101d8353a6f8f1f8905598b31c1a9e203b046782054650e094b061d822ec2dc617330599831142c16167306dd87eec16960acb142487aac2e912cc78fc4821242eaa0ab30ff2828543dc608cf061d858ec12961f4b0455826ec4ba60abb0ba4859cc159e0b330b5487e4c18aa0bc91aa6828ba6c8f384706ea8c91c507608ce9923c8e8c650e094b0495822ec66aa08889c23c7e241566363b06a7880ec119e23a319438252c125617eb058d830ec11760a450b7182ccc3e62160b0b3987eec15961eab175885d2462121f089943c5d54156609bb0b398282c7e0e388785da8a21e2d2a0c5512e982b3a7e0f16b30f1382c9c3cf60afb058b8339c19e6165d055e4b41e2eaa17e50f1a893ec72f608cf04c288e8c6c763a069b03c2ccc2c1616e29d03c21242eaa0ab30b598353c112a08e91f7d8252c137616730505833cc162e1717064b879ec1af60afb0bb387c1c197a0bc90fee829a4145e388d16c982b3a7df71f89055982f2c16360c3b0be887f442c6a16e30bd482c2c4fc124fb860087af46c760d4f0570820bc6fd634bd0b4c859043bfa1ed9112048dee5d621e0904558e28c1489257b8baa8e5ee1a2a3f3a94bdc5b641149317b8ba78a5d463862eb1123d8233c5d7636910bbd8caec1a9e0c991bf58eaea48f723a31b5d8252c11d62ebb1b488e3d42ef60ca70b7382b84105e39bb06a787f943f720a911d824e6ee18021ebd1bf58d2f42d3233e8975dc7eb4757536bb9c5d82aca4d773deb1d1d4eaee15c2082e955dc26e4617532bb85598d8ec2c2a1ee3061d8252c717716eb04dd88c8a617733eb0f5e482ee40763f3b9b1d8353a5e7708490baa85acc2d2a1e5504aa8315417920acf0f8382bec192e0cf305798d74a427732290b714f8ee160616430efe4d8ee3dc631d5043c4e8ee11d21f1d041782b844936243b1a1dca5d42e9d243b847c8e56c5077203b15564c0ee46a21634901dc21242eaa1ebd0b5983454193234db0f2a8255418aa0bc9048382c1c3e0e1e7b0bbd82bec2f0e1ec7056385b9c192e38d106c2833cc3bfa) (ReplayFast.packedGroup 6 0x94b0465822ec13b67ea0a108c2accb0221e8504f5837ac12961f4b045d82eec70921732ac08c7e24156643e104a5826ec2ce609130b99832ec15760b4b0fa587fac3e360d450f9885d24132a1f0514c05cf862d660b1704cb897aa87c3092b045d85ccc1666084506e282c22abc30ab3045582aac3d56094b0fa582b2c11760deb0fdd85ccc16661e8504898874a9dc316bd055987c8c10be1f1f3e7094b84186a2eb11e168238aa5c350e10f6283714d9c17ce184ea87e147d116ce1b270821142e6654e1bc7082aeac9c30b0905959e3863e961f1b0f82858d291c339dd0fee8c262a1c30b33055d87d2c2c761f051afa5bd863e0a7960a7b0c5cc412520941044459d862d7a0ab3055587aac3e960acb0f6d87eecc6c330310fbe50d862d7a08bb065d8252c16960adb0ff587df41a261644bcb0c7e24156648a1339087accf142099f060f95a8412961e4b0455836ac15b60a7b17589fa8419760abb0f5d82d2c3e960acb0ff587c6c2c761f2b31d096184148a16350f9887e542e9158618fc485af43eaa08150ba495e846b460b09068982ea43efa17a30f8555e8610020ab304588360414e21f09049087ea41a1608e2b1d0c20043f1216bd05598242c3c1617930b1a87df4102a0d130ba48d68c11620d81053887c2412421fa8bf50c5af42e660b33068985e4c3ef956a18b5e82acc12560b1b045d85ccc16660d13048585e4c3efa1edb06ed87d2c15960aab06658bac499821634bc50c365410a6314112e9522866bea085f0f8f830ec1476094b05a588a7c3fd608150f9882912ce4308010b5e82acccc42094b0f25822ac10360adb04dd8bac42ce623a3060f8787c453e1e15371087df414a60b330b1287aec12e20acb06c087cac2e6274c0b710c784c61d2326506a689722cc4316bd0559824ac2fd60b1b061d822ec2e660b3337e08784c47461ef3186c8307c3c3e2e09047187df42db61edb05a587d2c10760aab1758858d43d2a5ac0b7e0c7e241566167306dd82eec3f760b4b0fa582b2c1836083b0ba5837ac3d562eb1396085d24b3820c1f3560820543e623a010b1a567063f1241c10b1a8dfbc10521e1f3a60507063d2a6ec0bf60c344c14a61f7cb760c7e24e582174935608294c8d8308e30f7196b06155a1662b560c816c102a0c1eb960cda74133e0c1f0689933042c6a37d1142b53306188a74c19be882222a98308010fc4821242eaa16bd0559837a42fd21fe9040c8315c176e17cf0b97878042e021fbd0b3e8927c3e9217c92ea0879941aca0acf046788a7c47465d00aea0cd2fc2eaa0ab329808233c3cba1f0527c099c04cb0217e5064a87c541a9e76410b39826ec129608eb043c5d9062d660a0b067982c5c2e2e1f17044b879ec1af6177b047d85d9c3ff61f470be382b1c3c8e09850f5c9a104159e7301114f5a106180216d90f9282014180a16a10bf8824743c5a0abca7c0c7e242e9e3f231b5d8f3fc5d62174904a58dfbc12560c3b045d85ccc16660c450584879c45fd2558184d68a702cb0317550f5e82accce020bb50f138349c3cf6177b066382f1c15ce1f8704c2962042ce62dbf04a5822ac453e2eb1056785b645e3e1f2505c9831c416661ebb056587cac3e1217a1069c8f8ec117158818fc4826ec1b761fbb04a582d2c159608bb060d87aac1666174905c98f15ace031f890baa82acc18aa2eff2a8082b3ae603094b197f54c062eaa0b85058a87c14e2015d0184a5822ec166608532a80c59cc1b761fbb05a582b2c18361eab1a4f5c40618021f890baa82acc69fe3cff0ba7900042ce622af04dd836ec3f7617a104a582d2c15960b1b045d8306c3d560b33175885d24172616351b4e85a54159e0bb51a6d85b643c4e0c990f4c8dafa80031f890baa8bbfc176a1e270f3d859ec178e2dbf04a5822ac453e2eb10ba482b3c3f2a16d9181d8a1fa5dff17551fbf8315412960acf197fc22ec45ff085305994f3fe7e462eb11d824d3fe15661f551cdf8ddfc7efe094b1adf4fdfe506e36bb0ba74ddfe2eaa0bb50f13879ec2cf60a470ba382f1c5b7e094b12e98daec159e174f0b6c8a1fc19760abb05a587d2c3c36163b048a836e43d720c0505d18238a50ff0c01059982e4c3f2616a50517831c417e22af10b2085e843d3234da96dfc2acc6b7f0c3b045d89dc2737f0ab30b39826ec12960d3b045d8e9226d7f1e7b0b3d8291c2e8e0bc70b2087ae45d4616a49a5fc5d5415661eb3057988e8c119e0b151cef827541baa1f550f7985854521e173306a7822ec1576094b0fa585bac3fb6229f0b1d82b3c11c62c3f062a85d3c6fca1ed110404b0fe2eaa0bb50f138249c1a4e1e7b06bd85dec148e0ae706a387e1c6bbe174f04dc8df942f4230ba9aefc23e42d5a16629cefc7e242eaa1ebd0b5987c14473e0acf17cf8b17c129608ab048d8bac42e92265f0b1a85a54172a0bb50ba78789c2db21e7b052385d1c15ce0b1706798c57c193209990f5c877f43cc60c0498afcd36c2f423acf0b998584c7f3d265f8b8d87c6c16961f4b067582aec48bd2c5f8475822ec48bf08790b998353c2c260c991fcfc7ec415892f9f8baa85acc3d8e26250f3d859546399239f914f8252c11d608bb186c821e42e6636bd06568353c2c260a2f064c87974123a1fb11f3a48a7e3f1208ab040d8d27e6d3a1748924fc7c14763d389f8baa85acc1a4e1f171f8fcdbac17692f1f856387f1c130a08a49d8fc5d541566356f11b78b07c1baa1f55190f8252c7dde16730fdd879941aca0acb05678233c3d5637ee990fc2acc137639ef0b394b07e55de17550559859cc7dde094b17f78365475dd2fef90f785d526fdf1f890faa820544ba6174904a5859c4125608bb19aa82c2273df17551f778252c43df25d31d774fbbe2eaa08bb05998214c75df1e6505674abbe3f12175504dd836ec3f76094b05a582b2c2fd60c1b0f55879941aca0acf04678da74148a1f310ba448dbe2eaa23a306b28233a6adf366f0ba78a5d42f4226bb04d68c5ea7cdf0cf306aa82ed26cdf08490baa823e4749e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f890618828c416116ea98baa83754f55250093354c35dc2cca0976bd54c7a145d6216452c6452aa62d7a4b293e5485e0c3e0a2574be54dd2a41a0a1705061a9c9c2e9530a3924548bac4e4e209591f7c82584616948a9840087e24156616110f0883404ce6208d9163887a5452ea167314c0830543c120d44b594c5a1414494b29840087e2418621631326850ca610021f890baa82accfee26d8935e4830c4146216310407940a412ee166506bb821642cb24429058482b54e852094b061d822ec166608532e14859ccc92230d9047185b6c1696083b2d60570a61b760b4b041d91b02e853081b27c48214c14494429849587cac12960acb27c487aec45fd502985598244c97a20a4506ea82c2412561f2b04a582b2c15b609bb0f5d9b242d79308012064977246bea47890b1d82c846de95dc984009c324b1927cc938e48bac415562a9d0fa582c842ec22cccb8e4c2004bd920b2106508b6b43c715ec984009ab241296166b12c085d8465ba0d81120e82b62d59308010f25821ac1b020ad90bb08d1d2f99308010b5e8210c6e121e590599836042d76176116f6563262eaa0cd70b3287d5ae19309133968833844b0140c9852c859648f12674904898344c97a24008b3a4c23a410021f890b5e82acc94920a110f088280414925149059987f1410a60bc527c48252c12560b1b0584858d44a521ef3113e54526156608bb065d82aec12960b4b0fa593e2419d61e1b0f8d87acc1b2a22890b1a52926100274490599822ec2d76094b04658792c12d67d88ba24c200415661fc5042982f149f12094b049582c6c3e1216350bb087bcc1b022a2d0b3953e262d7a0ab3056d826ecc6c14789840082cdc6bea0c3b0b1d8252c3e961e4b0f359f6261b02176112c05b6262eaa63093398906c4b1a2598906b287c7ab31316bd37448bac41156094b045d82ccc1086085333b05ba26100216bd3c448210c3f8a085331448e6c412b234751f7c8350416116289840082acceb621e130b398abc41b760b2105a5831ac11b178898b5e82ccc11760cbb055d8252c16961f4b04dd82cec3e36163b3d8487a54e4e2178304715ec26156616350f79859ccc9622671058958c262d7a091306899abc497a240092f049e4242f063ff112ba5e426100216bd0fbe85b6c16960c6b0fac8336416422094af04c20042d7a0ad506ea94024e812094b045d82ccc10861f7d0b6d87b6c16961f4b063582aac19b20d0117585d02610021f890455821ac5d6216110f08834044c521758a804c2004a3e21f88a004c20043f1216bd055991a442ce60d95042982ccc11760abb04a587d2c1036095b06ad8336c15b60a7b0f8d858ec3efa1783062187c2c2dc676f10b1a835a483e251f18618858c4148941f18fff821b4155a1edd05b887bb2ede31fff0fc2828942ce20b71055687b72d5e31755059b8203c6bea1e65061d858ec3c76085f04a587d2c119608ab059582aec11362eb1059982f143f8a60f18b1a8311416117f71840087e242eaa16bd055987ffc1a0a1705061a8335413aa4dd13a3887c8c166e087d0bd9879941aca085f0f8f9c9c4166636bd0fe2993843e6208b11e0e82c843e421f09049582cac12961f4b0455836ac19b6163b0ba487d8c3f520aad0b6e5c9c6100208bb0f5d8252c1596086b0f95908c411b17471840087e242d7a0ab33f588244c3c2616f33398906c4eb620b33045d832ec3d76094b05a582b2c3c9608ab04f58206c15b609ab0f9585a143efa0a2505ac859c41b0254910ba45d6c6100216bd042187f143efa0adb0b6d8252c1696092b06359d2c283634eb10baa5fac62eaa47312b5893ac63cca0d65060f55ac6100216bd0559992c42ce609bb06dd8252c1696092b045d831ac166608430fe29d2c611b20b210f84592c62d7a08530599822ec1976094b05a5821ac13d6081b059d85a14144a0971046c826f416256731b5a885d528e630ab325e8914c42ce66531042982ccc3d760acb0f959d4c4138a084505845d4c6148a08b12098594c6bc6216bca298c5af41b76469105a5918c418d60b33042187d62826316bd2e18978c68c620b333f508210c2db6381d0fac518c6100208bb0f5d8252c1596086b0f9585d6484630b21065087c22b86308010fc485af43ffe08530599822ec86c2094b0bc182d6418861e4b040d8796c19b60a7b06c0828943e16161104888252416e21edd055687f3297a30ab30bf587fac12960b4b056d826ec19766c90a6e8c20043f1217550618828c42c620b0906b2834ac12ee0b4b0ff58291283a308010fc4923443d021631040785d54e9a258d10f32835dcf142469116e05cb461566166b04b58252c11960adb04dd85aecd92174d18baa88e8cd1a164d18baa8d68cd1a178d186898d68ab1a317553468c359412ed48d1840087e242eaa58910540828442c220911059b828041a020a4904a49f24496a26b5186b287d5a96a316bd055987ffc8d224b910f598244c182a1733045d832ec157616bb04a582d2c3e9608cb040d82a6c3cb60cdb056d87f6c3fd60c9b052d858ec1b360d451fe28341419aa7c510b298294c13ba6f910fbe5f1462d7a1fff0f1282dc4181209dd37c887df4a0a217630f5682ab4181a21c8a828c5af43ec608cd05c18263416e96f918b5e826f461d232650f3a83534141a1f630be68598a97230ab30b398214c1b2a0b33045d832ec1576094b05a587d2c10360cdb053d8296c11b6163b0f1282dc47f8a1fff062e93a442ec60ccca748c7ffc3e161edd055687d8a8d2316bd04dd82eec12961f4b045d87b6c2e667ec105995f2462eaa5c918f328335ad9237ea10b3953246197a749193708241aa9234f610400592462d7a1e131dbe8238ab12317550b5e82acc3cca0d6537b093b84ba220c1f0f0f85a1413d60deb05f58252c3e9608cb045d82eec13b6173305998294c10a66360ae88c7e24abc22eb1370887e142f0a08150b9985d2411761ebb04a582b2c13d61f2b0f42859c416116e11a1089184410a60d952a7082cca8c23099f0f42827ac17d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5525c25e1162eaa0c8f04a78593c3e1e088f204287e9418aa4b8505475be16c10a08910fe882f2c3f96094b0fa582b6c13366384a5c2c5d541a2a0c991a6d58e16100216bd06c68263476820cc10fbe87f4417060c2b1b9485b8ab30b608505b08c364129608ab1a0685af415660adb21428363413360d9b0fa58232c2c7616bb0b7182ccc2e66160b06c193e22850b08010b5e8972419821f7d0fe887f2c18561f4b05658266c1276098d05c185b8aa10b1fcb1a105821672fa1ee2a042c2994174a168eaf82c22ec15764f0584a587d2c1376163b2382d79642dc57b05842485d543d7a0c9d286c918142bfa081f04259e41417921e55229c82bc42de266050b2f5e416180209070583879ec2ef6080705bd82e242f120bb11dc0859042cbe09f13302d94e42efd4605bafc9c814195e4658b502c2294e13209d2b902df01494b2177b04738a032f80b0c01042485d542d660bc9151e8241c1a0e0b070f83879ec1af6177b057d8201c2ece1f47064b82e242f120abd065e82ec42cba164129dc87a842d427df90679825543d1631a2befcc7af42d6616a304d182812ebf30c01042485d543d7a16b3349c85ec417624e79341c82f24120e0d07058387c1c3cf60d7b0bbd82bec100e17870bb387d1c2f4e0b7b064b82e24a7720955062a8acb42c8209f10f5085a84134260f9045e8597419e616a30f51822b2c1f31ebd0b59858b4140a09a3067982bccb6f15779846c87892cef3230d04dd51de615263fd112f456de61566084b26bc8def46d7a0c1f0fd297fa4d63251191b14535e615660b9f068f82e948d222a2f0b398d03410a65fe9055d8adf43e960b61064887f2c3fa14e798600821242eaa1ebd3adc82f24120e0d07058385c1c3e0e1e7b06bd85dec11f60afb04038789c3e8e0b7b0f238325c17120bb529dc97ee4143216190602878b410095fb9860085d543d7a16b30b208c68c3d4216a10b51820143d72089511f554ee618021f4f04258ee042c821f6f04f896ae2eb7342b90fa78212c94b2177b0f4399ae4171208070f3d8331c178e081704c29aae4147a1fdd143e9eae2cd730af10b789eae63ede5ab9b29c87bbad5730c0105c4879a4100e08d113d050ae6fa724a590bbd8231c134e1fa7047387c5c1b2e64d90600821243d7a16b3061e822f414ba165d229c8593419e60af10678821a42de20d630b20822b41b16097b0ba182f4c1af60c16be9cc212c8a720af10b7885b3c2c5e65399bde8daf28a730b89050385dec50d569398600821243d7a178904038301c140e1e7b06bd85dec2cf60907054385d1c3d4e0ba704338799c15ce0817058b8265c2cce0d27047382f24d0724039050c858643e9e0ad104025a0e6109217550b348b7f43caa17eea01cc30042eaa16b305da9c36410160a5d069e9936419e6164d396c8212cb3b216f11b70828b411a21fed0b2082e4c2da61e410fb78adf4f3b30ba505995676618021ebd063687bbc6f7a36bd0fb782bc45e1a1e2d04688362c2c820b930569858cc3bfa16130b7a823b2e5b31ebd05688a1ac1ac639e104568781415e20d8b046182f4ac9b31ebd0b5985a8c134617ef056885812e1b30c3d045e543663cba09b10bc48201c180e0a070f3d835ec2ef60867044387c9c2cce1fe7047382af4dab21ebd0b5987f8c18261f6cb6acdd5647b9a0c6cbaacc30043d7a1f6d0bb68320ca2b20aa90fe087b343de951598baa85acc2fe60b1506c957966156608631c10539662eca1754bb2cc22e4153266598f50859028cb336913d2cc5dec3f0e2b2cb52cc26842e594a59860082dec140e2682b12ccaf0419714259842485d543e2a58590fbc8351c1af60c070fb39e16664821788ac2cc21241a5208a90bc482af44e220a06a02cc7d942ea97f9986718c8a47eb96f9985bd87e1c11720cb90f6c8d62a8f3308010b5e8212c3dc60c3b051d858ec12960b4b0fa58792c1ad60adb0fd5833ac13360abb224c85ccc16660c0320cc87ed410ea168ca0ccc20042d7a1f7d0fc18314c56ea15f7051b88b7416823ff1048982262953316bd1b1d87b8c18063a51061d5f266823216e2ae4cc5af415660de305f1834cc109631c8a24cc20043f121679043c828442d7170998baa85acc12aa0c8b054583014197a26e10ba35dc662eaa16b3062a85d4c7e3d7b198f8e85e3ab6331f1d051f5ac662d7a43190b9982ccc1a262c50a18cd74642d797d198f8e836faba3309c3056187df29a3361a904db5d4663cf617871596594662d720a78a28cc200444521f091a2d822c46e9971198bb382af2a2331f93042982e7a823316bd05599a8642ce609bb05dd8252c3e9608bb0f6d8edf416656a198b5e82acc2f46160b0fbe9bfa416657c19855985bac13761673063185e542ff164198b4c877f288330abd065e859745d216819855982b6c13766c90a80cc3004197208b90be089802bfd31fa505995bfa66f220adaa7f4c20042d7a1e4b06b585bac15b61f7d0b8c82c641b020ab91efa58fa63f120ab30f7287a12bbd3091306a25b7a63f121ea918845d7a62d7a1f2b18d882b2c1b061ebb05995a7a651e20ab2a4f4c20042d7a41d13e348375c11ee1f3f0f80829f411d217553d7487994133d7ae98baa9b9a4d1d21733045d82aec12961f4b043587c6c147208d906b287a543c3e1635040a87f944e7968e9851c85d5415660d650f0f8244c92d21e9526b482ccc11760abb04a587d2c10360cdb04dd829ec3e36163b0b39858d418c629c13b7887c2a9ad30ab3042987f142ce609bb04a5824ac163660f0a4b4c2acc11b27271063582ccc1696085310385b9a62eaa0ab3068285c1411b272710635835942e660b3305a58787c10a60dbb1c245f1a62d7a43290b99822ec19760abb0f5d8252c16961f4b05658792c1156086b04f5826ec3fd61f1b0b1d87cace7520b370407821f46bea2eb1068285c14e4e173a98baa92aa4dd5261a90f42936a4b92255a8a6d4c34142e0a4630aad4c2004a35241b123188d68c116230b5059083602a3537cc938e4586a61002) (ReplayFast.packedGroup 6 0x8490b59859ec16f61e7b0bbd8789c2ece0b070f8b833ccacea0b9f0bee85bc449da08bcab3ac21242eaa0af10b2a82f2416520bb4a53ac7af42f12527584038581c3cf608fb0b3d82b9c108e1dfd2a3ac300412460cb9045c824641b3209991451859041bb20c1ea03ac5d542d660d9f06df857c4171208070503879ec2ef61e67058b8239c19e617dd0b2a832f43fda0c2d39f05b6d6151a62a4a6dac5d542d660d27047387c5c176a3711045e5a6d6100216bd06c187e0cd98a168d0ba082632bd6b17892a5a82e229d6b0cf13b5ac26c4179156b58fff824dcb78a17bebd5ac7af4100e1e070f3d82bec15ce0d1721ca50ad62d7a0ccb396282b2c1b06246cba5ac2bc4bc6954b586008212413e24134bc5acd3842ce558b58f03982d415f60823068b822cac16b1ebd04038781c3cf60afb05738345c3bfa1623045951cd62d7a09bb05dd8252c3e960c3b0f6d8edf42dc543358f0b9ce54104608b2b69ac300410920b170f8b8325c3cf6177b057d8201c16f61f070bc482e24826b16410b78978d62d620bc8b71ac5dc4132a3b6cbb1ac2124120e21751cf0518d614a65d54bd1ad28d410915a358b28829442cc54a358b3d82dec3cf6177b040382c1c2f120b8904d885bc417915435864887d32c86b080105b0826341b1a0bcd3ee2520d610021f890baa87ffc146216310f1885edc3bee17f706078243c2c021e49218a87bdc3e3a5ad50f529375412ca0d772eaa8294cf5a94dd58baa85af4f5aa5d5506c18210c2dc60c3b0b1d8252c3e96081b059582aecac2a082506bb8599412ee58c5048985ccaf5ab31c9059956b5615661fff3aaa8f004162e1f17064b879ec2ef60afb040387c1ca6aa0b892baa97554b18a5b550f598c3641666094b2f828356c19b60ddd0fd685bb4a629575585d287e941aee218104bb56d5614a60c5306bb857c42bed535584db82994baaa75e93b2a57556f42a0ab2b6aac314c3f2663c4baaac5af49b2a16e3061d858ec12961f4b040d8356c15b609bb059582aec3efa7b952b2a92e52ecab08e9268c559563f5a4855258a830042d7a0ab30f7685bb413ea0c43046e85c2c197a282104928239c2f120d770bbd8329c77020c210bc652156156616730b198244c1666097705d285ec41aee3fdd10c0879742ef63690bdcad2e543f5a0c53258a52e56d32a09b6b9cac7af42dce1e1721cac77f4116609030f995b6563cf60ae6a6cac5af417467f152cca8360ce0497995868685902b32b51950f715a65611d20a65268c5c65611d20bd0a8cac5d542d7a0ab30b59830ec2c76094b0fa58206c1ab60adb04dd82cac3efa25a12b0a85e8c170617830b3b824942ce61eed06bb87eb415e615f7062a82f74197a17670f3d82c5ce7c216d306795fc562d7a1ee3061d8252c1ab60adb0fbe82e0c1b061eed0fd692c562bee731585ee9a452a62b49150afb58c5613421640a18ac2a348c297d158492823542c496d158f33934563cf60806ba8ac7f5411aa1fd10be887a447a821750b48ad3244922b084905ee88fd413e216f11c7182f22bc2b1ebd312c8af0415060cb2ab0ac235415aa4d18a30ac7f4cd4297a15b1e287accb9496a158baa85af43dc60c3b051d858ec12960b4b0fa582b6c3f560ceb055d87df43d067fe50f5282ccc2e6658c505298244ccd517fe58baa87af4d3ca08b51e0087c5c2ef616e70efe9cf94136e0a651ce85cf968bca0b330b999631414a60c530489835dc2bee09770b8e886028bcb1fa504bb826644e0169e5b3d287b5414ca0ba5063287e94136e0d77044c825dc2eaa0c9d3db2886042caa177b069382ed41a2a0c770f48859e285cb16bd04de82ff43dc60c3b051d8252c16960bdb0f3a87af4193a17b13db285e24141608070b0393e243cf608fb0b0182b9c108e09191d7a5ed962d660c9d0bd888604ccca1788a9b2c2acccf4a63c5050587accb94a25c92a3282ccc2e661f9304298344c2bee0d771994825dc123a16b30570826dc2be217b110c082e24cccb177b04038301c160e0c8706938239c3e2e1e7b06bd833cc10ce1f270b3387f9cee8954658559822ec157616bb2f828252c3e9608cb054d8356c2c760d9b0b7185a341a16160b0b7685832cf4b16bd04de9631415e617550b5e85acc3dc6163b0fa582aec1666173305c987e0c14a60c5304898add41aee15f704bb8247415c209b70af8886041712177b040387c5c1b2e1e7b06798799c2fba16550ff688fd4185a0d8ab152da2942dae0ddf2fe257296d18a16bcb652c5af43dc6163b0fa582aec16661f8312308add2d14b08010fc485d542d7a40250508858443c220911052b82f5c166e1737055b834041096762504de87b8c18760a3b0b1d8252c16961f4b06758296c15764125046a87b54174a1fa51314829e419ae6e250fab50496156658c51c0885ccadc4b0b5722228255aec4b16bd105687b8c1876163b04a587d2c15361e5b056d8266c15761f7d261287f5417a14c25855989724c78a0b330b468582c3f261e0b041685832e04b1f7d118682b6ac04b0c9d0fcb50096bb8a0cbf2fe2c212c8d8a4fc5905687b8c66520c3b04a5822acfd895bc5923082632d78b1ee3051d82d2c14b608ccb1e2d9de4a18943c585dd859cafb8b0cc106e8577162d7a0ab3312287c8cab8b0ce3061d858ec1276094b0fa582b2c3c9608ab04cd830acbd897ec5bb6282002bd8b0801123083634ed8b340d1cbe833043fa146c5923082d842e96397d0fa58f7b2e58b1e4b0ba58252c3e960c3b05dd9e312d98b1e9b04cd8252c3e9609bb0b1d9e316419a16e2ac62cffc4f93168c58fbe9046442760adaa862c2acc2ce630d904a593e242e663c511ce05dd16109217550b2e85c547fba0bb5052a9b564179173458fc485af415661fff0fbe8290c106617930629859cc2be6085d04a685d243f9a2ba0a4a2c30042eaa1ebd0bc48201c180e0a070f3d835ec2ef6167b057385bec104e0d270b20877f4176a34d10b10589165aa27b050425966143faa644537c282d84c109644585329e112888b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5d06798595412aa31c90b4f826e42e660b33052996d7495320baeb16edc5742d7a16b32fae82d7419e60a0b0b4598f14137a48352f769b6d4166630d9055d97c1412961f4b352e57d7615524db50b8882bccc23a25c923aec7ffc53ea1ee2adaec21243d7a0b6305ae822a4eaba203d05bc5f5763cba0aa90b889af129abb2d29051d5d576109217550b5982d7411520cf30fbc825541371715d84079b6d4c2bb1fad0fdf505762d7a1ebd0b098344c19da1ee31fe8830ec3bfa094b0f418d542d4bb459d04dd858ec60c1525d8fff87bfc2bfe17f7056f82cfc98bb1f053a2ecc72488b9545d84898344cc239445d8b9982ccc1a265eecb42ec22ec1576094b0fa5822ac3e36340d0b1a57e762faa0ba50fd28287c12ee0c1f36da8ee04123e177b337a936d2e73b16e324f68b8641875439d842485d5416521f150bc487ae4100e1e7b0523516762d665a9d0fd698a742ef608e70f8b99a7419e60af3308e82e943f4a56f53db28247acd3b083d234ec797411797a9d84918c5d2b53b08493a4e82f24160e177b314ec7eb4f5aa7c9d85d287e94adea2181048f5d2762eaa16a90fd697c7415e6611d05d287e94adea091f27f6829542e2a3f10af8ec5d54b7da1e3535f687e242d661f1706cb9a47419e61f9d069e8362c174616e3061d828ec12960b4b045582e6c14b61749052685a441999691d8b598239c3e2e3b11045e58476b18a5d54a08ec5acc100e0a071410879ec2ef6098b058b8c52a8c3b0849069382c9c2ef60afb05038339cf0b1621d842482ca419523fdcae0ec79749b696c1dadc68ca02983b08490baa940742ef60a0705c4831a414d20bb51d5e822f2a03b08490baa8349c11ce0bb50b34822f29fdb0b7b050382e2465060af1060f5efb63d2239d4adf6d2fb4d7db177b252c52fb62eaa16b3069387c5c7cdd43ed8424830f43f5a0cbd0bb38239c3cf6177b05d38281c3e5a086905c4527b62dc61f0b17a6830eac3db167b04838ca0c17915eed8f5e85acc3ffe0b93272c91cd4ae5a0afd0f7e82a8c13461f730b9b827fc856a7f6d3d7a8317ad9db0a5d386c533b6180208490f138349c3cf6177b0b3d8241c140e70ed8bc482e2417624eb50b205fdb6193a1fd323b65bdb6171208070f3d8331c178e3b98a3b6c5d542d7a5fad36da821fc9cda1e353812821242eaa0c5306bf857c4171208070503879ec2ef60907066382f1c11ce0ca504c282c5417921fdd0fd6832f29cdb08490baa85af4a29a0d8304218314c2dc60d7f061d857c412960b89045585bac100e0a070f3d85dec120e0d2705da85a5414aa0c5505e485fbc2f921ff90f2889482bf5b0801060087e242eaa16bd055982cd4116a514d06c18210c18a617930b71835fc2ce60c3b051d858ec2be2094b05a587d2c171208ab0b7587eac19d60c7b055d8201c180e1e7b06bd859ec198e0bc706a38271c2d4a0ca504c282e1478d60d6f0b0a982b411aa0833063285b641bb217ef0b2087fe43c820d81044c82d442cf22c110ba4582b6180217330b0985ec4158a0dd90f4c85902ae5b1755386682cd4116a62cd39965acb62f12502d05c45ccb6109216b3249682e742f3a564d3d7a85e7ca29a0c530b3f857c417126d150bf65a4b648c21fd0a496c30043d7a1fff3d16828643c320b2f1e0085c5cf5ea0d7b0b6785f1c11497a2db566980b478020b170f8b8325c3cf6177b057d8201c16f61f070bc482e24a96a502d34165e0b665061eb105e45a0b6f5ea514d062982e7aa05b56cd0424580b62d7a1fff3d7a87e7ce04a0c010f5e82acc2d661fff0f418314c2f261e7f0b39857c415e60b8904038301c3cf60d7b0b3d8331c178e1e67057382c5c138e0ca50b52877f419e60985044587fb41b4209930bd88d732ad9b74b51dc059b361802625915e09d962b59b6659045c5ab36a29a0c53064e87ffce29962cd8f5e85acc3ffe0a130eff9ebd42cbe0c9d28a68314c2efe15f105c488034194970cd8b5e87af42d661fff32a68304c16e61dff26a69c094f5ea0c530b2f85dfc2be20b890403879ec3cce0bdd0bf65f5362eaa0c99068a823129a9b1e9d04ce9b6d414fd654da32695934c29a1fff28a68314ce29b0d1d0f3f54536e04a16bcb0a6c5af43d3a171d04ce9b6d41b7e0c533812559363ffe0c9d0fbf51936109216b30fff921341b3a0b9d049787dfc117a08e70bbd8281c17127af50bcf857c44302167f058f87e94daa9484d860087af49b1a0a190f0c9de34f5ea16ceb7c6c5d24132a2980bbc6d76342be26b8d0b1751e3619e67519058b56e36fb1a1754b5c6c5d54daaa1fa506678acb465027d8d858a88732bb1b0b89100682a929b1b16bd0f5e82acc3ffe1fd3277a824dc856a7af50fcf9cc341712080705038581c3cf6177b047d859ec120e0bc7057382c5c1a4e08473586922343d060d830bc9877f42dc61673061d828ec12960b4b04f587fac3d0a5474a446c21242eaa1ebd0fff97554f41a1fa505e485c7c14aa0ca50b5282ed4168a0bd915f55ac363ffe490d0bdf5cc3610921fff0578857c43cfe0c5336aa87e942e3e21810bbd82c1c1a4e1f173d0682f22921b084905c48201c140e1e7b0bbd8241c178e0b170693940341792580d3d06c5d542d7a0ab30b5987ffc3efa5d55056d87e941296171f061d82c542dc60bb50b0585954f169580d8b5e8360c3f066cc52b5a54036100217550b5e85aa414aa16a505da87e642fca1ee3061d828ec2c76094b05a587d2c3c5608ab06d58796c19b60adb0bed831ec13361f7d06c187e0c18a66ca534da85a34131a08f10fea823541b02092139a253bd62d7a5af5381255bd6c54a0d9eb37ac2d743f5a2b10bd7ac2e948c695af58b5e87a0c1b0616e3061d828ec12960b4b04f587fac14a654f4ba7ac36642c8154f58f429b6d4b1e944f5860092dd4109158f58f5e82acc18a617930b3982bcc80ea4a7527ba949d417114f75860082124aaea637505cf87bc415e2164125bac20842d6233911bf558dd6180254b504f882c1c2c82177b04108dfaaaaeb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b35945af8e3d7a16b30679824f416aa1f5d31a1877f4121a0963066899a0c1a5965e38bba85d742ed979e3860085d543ffe0aed3cc19b08cc0c609f10af89558c176a5ae30aff82b7cba061f0504d69138ab5c76ce30b5885e24140e177b04739c58c2d6669a328b15b38e2d665f833761833cc16ba61c2a271c5acc3ffe16b10bc48201c180e16070f3d835ec11f60a27040b8221c108e636305aa8282c2d16516305468787416b662fd0bad58d8e2eaa16b304aa833cc98c646230fae82aa2aac70d2727c185dec2d620a070bc45a58e3c1a0deca4b1c7a44f4c571638fd68e38aa2c717550b599318c3ce609552fc185ac42f120a070bbd97074b4c57a63905682f42b4c71fff0f7f857fc126e17f7069782b7c167e48a30bdf5b18e122615f2a631dbb0c2d62178906038581c1af608fb04438599c2d2e084728515818e2eaa16b305c48201c180e0a070b03879ec1af6177b047d859ec3df60a270f338205c110e16670b4b8349c11ce0847055382ed4a34649a30b59879ccb83969a38b459268ebc060cf2b8d1dce74156551a3860087af42d661fff0f7f857fc126e17f7069782b7c167e67230bdf826c48946168b067987d74155263430efe87b4c2e860b55231192f0c2c8144a38baa87ffca14609552451c37bc1a0a2d50a851c30043d7a16b306799bb0c3eba0aa931a185f0475e9672385469b88cd6465f8337615ac8e2d661fff0f2085ac43c1a1fed04c5833d419e61e1d0bc687d7416b6175b065682aa412961f4b0b88822ac3f961f051fce9788e681a0bd0b711c5acc2d160cf3221185ac4e4454623860085f0471a20d390b928374ae4471ebd0fae98d0c19ea1dfd058697b0ad8470b17369a879ec13e26423840382e2288470c010f5e9770c171208070603879ec1af6167b0f7d8289c2cce164104d887d74c6861dfd0f6987d0c9c060b54a5e1c5d543d7a0c5506688374c3e860ba0aee1c300413e215f10b20859ec12f61e7b06bd85e1c2c4e0c1705aa9c10c1ba561c38600827c413da4d02af61c590c3f196ec3860085accab060b8904038301c140e1e7b06bd85dec2cf61efb05138799c162e166704738590419e61e2105799c30cbc061fff0aff82cfcc18570c38fff9780c3dfd60c38fff97d0cbc060d2eafa1c7ffcee865e03056f5dd0e3ffe7d432f01824dc2fee17bf04e687c143d5a5343906e9220ac6873fd10549833b2fa871fff054685c343fda09b10fae8787416b6175b0fad8252c3e960acb04dd858ec3d760ab30fff859cc8c86424305d282f743f3d46438baa87ffc18aa0bdd06f7834143ffe558106f75090e3d7a1fff05aa82f743f3e08530668878cc174216130fec833b411ea1dfcb821c2764448150438b5e82acc1bc60be30f1957e0e2d66168b33c153e0e18021e271e208349acf070c010baa85accab060b8904038281c3cf6177b0b3d8799c1a4e164105da8262c6a515583be8183002cb074b032c4197a0af3070ae70b7387b9c3cf6177b057d8201c160e0cfb2f5a57a0ed90671033d4190a0ce6066d02b341c2eb42c9a08acbd41c7af4a5065a030b899b00c3e655283b9fe9ead449c54283868b82bec3c0e24e2b641c5d5499da0bb504d885e24100e6d953cfe5620e1092172928fe5220e4fda2461040083604415a0c91180e8374416d2340d0ba899c0e19560b4b06e55ec0e2ef63b80ad81dbff499f96b03b36682e22960716b128fe5cc0e3e267102a981c7eb418fd63038fd687bda86070cdd24f65f40e13e25d03bd1a85902da073d110f5e5340e2c8208bd1370859eaca07167b067d879ec15f617870b0b97ff2e20716b30679826c4162e7e03a68a85e22bc070b5d1ee65b80e68da0ccaa701c32345ac57603860087dec108e16410bec822e2b4071dfd0573879ec100e24e2a901c2acccef216730f298a5e49ff96c03b9fe8ad8418162fcd054b85a5c3d2e1e7b06bd85dec120e081706039acb4d7fa1788affec7b9c8df96ffd84d8947f29ffb0a6b050d95de2affb0ab30ba59cb143e96086321e25aff6171254b50be95cff618021617068b879ec15f6167b040b8781c2c820b8904f887bc42fa579fd8f0394bf415f60d16a4fec23ec154e084ca8fec5e24c3fb08070b038781c3cf608fb057d82b9c108e0d17237ec7af457825e150459822e43e861dfca97edb3f42d6562fd84a587d2c1376163b19d05b3f62d162860a67ec2004180217550f5e87ffc1362178904038301c140e16070f3d835ec2ef608fb0b3d8291c198e0ae7058b857ec110e0d4704e38599c17ce169706938211c176a1695369e85f543daa0ba50fd2921f43dfe15ff049b85fdc1a5e0adf059f87e7c2e3e0c5504dc837bc61761e6f04d6961f4123209990f4c877f42c820bd90f10822e441b20a230f7185efc14764fc505a582504f0fb0ceb0b3c561f61a720d250fa2521f6823a0cad0b5e82acc174a1fa50f2e82aa42e2245bd2dde8378c17c67bbd98e4858cab77b17550b5e91cf4ad7a1e7d04078217c3e3e6db5062a85eb4a97a09b9185d85e428b7b1f890baa82acc13ca169f050f83154137230bb05d797af63dc631d5053c53af63dc64d5d066655af6100216bd355e87ed418ea6bc4b55ec2aa42f5a60bd36da952f4bf3a17550bc887eb4adea0c55155d552f618021ebd05c085f04917a3d75048f522f6651a0d850692834e2c17b1ebd241a825dc1aee0bfd280c877f4144642e50f7b51cf6100216bd05f485fa43fd20819062b82edc3d9e172f17718b28ada7b08010b5e87ffcfc7a0be90bf487fa410320c5705db87b3c1a5e172f05578a7aafc7b1fff27ee87bfc2bfe17f7056f82cfc3e0a09ad0b5994974987a0cf30579984744b921f5d055485c448eb94c3d8baa87ffc1416165504aa98f143f3e0def05298356459b9503d8f5e85acc16c61f7905bc87fcc40794fdda08e832b43e0a08010b5e92f743f6a0c753eae52f76b93262dd0fc482acc15ca09e50f6f9077415524db518e485ccc2c26415d06058287c158a091906bc8d8ec175d41dd8baa85acc16ba) (ReplayFast.packedGroup 6 0xa370afb82734a6856aab8baa85acc2d524a590bbd877ec3d0e0c27047387c5c1b2e369136769e6cc2fca1e3538959e60cf46a16f10fee9662c3cd208bd04038581c2cba1e7b047d833cc130e1e67042392caec6560d152ed99a62ac6570a950bd89d4aafa571ebd06698362c16861fecba95c78b411a20a2d0fc88362c17da0cd3053692512e257175532a59d52c9856389f068a822541416691d0fce9e8acd456091ebd15c30741a3e6a2b8f7182acc18760a3b04a582d2c13760c7b3631859ca98571f8923e58307414de0a370afb87b8c415a27ed061d828ec12960b4b0455835ac19d6174906c8829e4634216b8a3e5c20043f1216bd0f7b820dc18de0dbf0f71830ec1476094b05a5822ac1ad609bb06758326c14b6174906c8829e42cf216b93b659d7cc3f3a16cd0f608280c16e976cb855982a54123e0af30b2e82c642ce608bd109485e543f2608dd24f65f32e10921ed50fd282e941466794b05e4929642ef61dfb0f438309c11ce1f171b4899d2c14ba75f3045e8247c3fba0c1d068f59d2e2eaa79b30f1a9752c713e0d15048f8307c183a0af12ed98347aba97604b32a59792cea970c7f060e82dfaca971fbf060e825faf29709070583879ec2ef608070bc485ec417623b81060f5792e2eaa0ab30b5992964f366177b0f1a877ec3d0e0c27047387c5c6d22604b362583074c896091eb625c5d54156616b3068f9912eebe617150fce833cc3dc60a0b061d8d1941475604b8b599e8d42de21fdd2cc5822f43cd208070603859743cf60d7b067982a54198e16fb04e385ec4d5721f910f169562c2da673e0aac5c36144d921e9904b683312b3173ec106005a62e3d7a4539355c878b411a273e10669877f4187234d1069c5da2edae651f3254559a2e100216bd0fda821d4bee60a3ea545c20042d7a500b324587ed410ea168d04cd87d2c2c761f050f715922e3f120ab3370582b9413ca1edf0f8292ecc180208492e8582f24120e0b070f3d85dec100e0b7b0bc482e24176216411dc0827c42d3e08df18e48daf2ba171755252c9e6cc2ef61e350f438365c6d22389f18e4828f4166649b305c99cd4c1b161e2d1b705b82e109217552c0585ec42f1208070503879ec2ef6090705e49d7cc3f3a79b3068a820043f121f0536da9b6cc14621e31058094d92b0171f0538055a02e10be36bd04bf5c02eb1a66db4a805c5d7c3f7e0a3f0f7b820dcefe64c5d048f5dfce109217550bd885e24100e0a070f3d85dec120e369105e485aa4f3660d15063782c148be575f38baa9a4742e2a4c1ca2f9c5d54f366171504e697c7417267ad4a8f9c21242eaa16b30bea87f543f4a0ba533b99c3cc3f7e0a3f0f7b9f274123e0d9f0bbd82c1c3d0e0d270f8b82f2415e20a5505da834542e2a0c6f0679828f43cd2085124b15c3ce100216bd37b987ed410ea5f73919485a32dee76db504079634cb8e64834b3b9c21242eaa0a1f0b4f886042ef60b07069382f2414aa0bb5068a92ecadae716bd0559835f41bc60be30439831cc196e1e0f063e82ecc18fe1633045d82aec2d76094b0fa58232c3c9608ab0fed87f2c2c760d9b2539c7c1463422b7d0b71990d42cc57c738b5482f22b8e742e506bb5b1ce3d7a1f870b738dface0866418a239c7eb46d22177b05bd8281c194e178905c4901ce1802084905d8929642c820bc904d08241c2f1a1e7b06b69c462d76761ed042452ece3f120ab3057282794175e084b34d9576ce2da66f6cb6d9c5af4156608a304b78212c3d224ebcbcd9d6fb42cba4c1cb4d9c7a44bd7949b38baa82ccc6d7a173305c98314c2d3e4a99057882ebc1a2a6f6cb359d40f48d67373d05c85eace10921f490be48212cf96572b38f5e8780c11060cb8a159c91f41b017cb3842485d542d665d530bf2878d416520ca9058a87c54192a1f2921ce85e24100e0c0705038581c3c0e1e7b06bd85dec11f60afb0b3d85d1c10ce0ae7058b85bec2cce1fe7047382a9c1a2e0cf3050599f4c151a1f0504d6944ccac661fff331982b7aa26716b30fff857fc7da608bd063682a2cb16a4fd2ab19d18cccc671fad310e518ce18021ebd0fff87bfc2fee0d2f059f85c7c806668332c5a8354c3bfa162306598320c15061f8d0b109e652d0671fa53a2e87ffcdfa60aed0f0e500ce52f2175abfe9c2d6c9e0a175ab7e9c31b49fa7176d0fb6823d41b2567d38fff93b4c7da61eff0aff824dc2fee0d2f056f82cfc3cde17bf058287ab418021ebd0fff858f44aa20def06b19cf842c0a0cd30668877f42c820d990b7a858829da71fff226987bfc2bfe09370bfb834bc15be0b3f0f3f879bc2e3e17bf058287ab4183a1fa523cc98f1449c26ca4a269c20f4117978d38fd291172b1a708010fc4828c4101e08010fc4878c416021ef704bb87e94a6c97753840085af417d217e90ff482064176e172f16515cd4e145e0dbf046f82dfc2bee6db4aea9d6c0ccb0679e335299d94c13621e5d0bc48ff74100e0c070f3d835ec10ce08870f938599c3fce0c6d3aac5d94e3f5a1755230e82ed449c61fad208e5a94e18021f89042485d543d7a16b30fff87bfc2bfe09370bfb834bc15be0b3f0f3f830742f7e09b10bc48201c180e0a070f3d835ec2ef6167b05238331c144e1ea705d38219c16ce0ae7058b85bec1a8e166705f387f9c2d2e0d27063682ed42d2a65e30b26826b4a92616410f20833d43e0a176d0476822a43eba16130b10833cc150609550b2a8364c1bde1f9f05c28838441b20ba50b2985d2412b26e351bc8878caa9271e210f8287e242eaa1ebd055985acc3ffe4d130b2a87bc418aa0cf306f782bcc3eba6343107087db43bfa17490f49820e4130a67792ec6859cc17260c63056e9c68a9a271f89042485d54156616b30fff87e7c174a165335f18282c3ce6095506f7826e441c220d90ba487dc480261f9d0454940f43cde09910f7193af418760a3b04a582d2c13d6081b05cd826ec19d61e250512829342ce6370106ac85a1414c64fe8a009c5db43eda08f50b098364c3c660b85045d8252c13d6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76873f43824c42f117e87860092a1c10916e87905685f429d0f0c9d2edd5da1e133a61fcab43c20042d7a0d8d04c6879d412ea6486a543c2674b80d7287844e927eaa50f08011c5890aca850f08011c5883634131a1e7504ba8f3241b01648785fa9e21a890f7ab32bf55e21e3bea3540ac43c20043f121fff0608828442c221e1105a482e5c14ae16d705eb858dc126e1737055b828041a021f053e835cc1e2eaa17dd04aa82d4c1b157d07851c91becd3f65907051a883341376094b05e582f42b20f7a072883947ecf00e6024a883c5d54b00e0a8d270385d94f00e1f96a703de01c3f2e697b3d599081c8fd57a078baa83214150a0b5704ab96bec461a7c18a103c300410925c07b281959ecc3fa7407bd5982e2475060bc8a203deacc8fd57807905689142b00f083738fd85d5497f66bfb0fcb85b842eca16cb0f659ebec12961f4b0642826ec2c76216105ab5afee11d27a62a5fdc5d542d6a09b51e0082c5c3e2e1e7b0bbd8229c6fd61fad32fdc7af4fd3609230b4183132d3f717a138fd527ee578274fab8fdc82b4602151fb8f8e820dac3f716bd2b7d9b3142dc6098d0b1d87e0c7f1956fb8b5e82e0c56e946fb84b49e98af5f76afb0fcb56bee2c2a5ebcb57ddeacc88e54afb8b5e87b8c56ea0c3b0bfa8e942f9f70cbd041e830f499f7677b05e45d3ee11660cb30f5e85acc11261f130efe8354c19e570fb8f5e85b9c3c2e08b3065987d4c77816f7bb40d822e29ef71ed904ec9806aaef70d990efe59dee529616b2a3bdc5e142d097b7b842485acc17921f07057d8325c19e61f130b2e82db2baf7175535dd87954713d757b843190c0aaaf70d7704cf895441b3d797ba53d85e22b2f71e9135e25a5ee78020b170f8b8325c3cf6177b057d8201c3e0e4e7bb93d85e22ecf716a1352c559ee120e0b070f3d85dec2f0e1617313d529eef05a0848b93dc212494b276b4b13dc5b9c8df9427b861d824ec12960acb04e5830aca8f708010fe882f4412421750ac3dc20043f120ad50fca85d241422161105e85feee11d20908afddc5dec16f6202aa7ddc5acc11ce1f170679859747b997bbb85038329cc1356bbb842485acc160e08e70f8b82f24561a08bcaeddc7c142eaa1ebd339d826dcc93652bb04da8f004906a0b170f8b8225c17fa0a650f3d85dec11f617870b73877f471a209193c68825dc80360a231ce887bdaa57763db0b5e920d4e04a58bb0baa832142cee1fa3047485b8c55a261a8ac5dc5d543daa08650bd283214150a1677063b87e8c2dc60a3b05a587eac8875673b8baa85af43d7a0a39331d82e2c136a3c01241a82c5c3e2e6c2304de82ff43cf6177b0afb8201c2f0e0b7b0b7395d542f121dfd31e29b5544b923e410599822e4a8ca0a230f7b598ee2eaa63db0425920d4190a0a850b3b831dc70da25a10b71828ec16961fab3c1d87b543f4a443b844c9efb2f0771755042597554c23a4835148783214150a1677063b87e8c19c60a3b0b1d82d2c3e961fab055d85ccc3d22545d044c8e752c7b716bd04de82ff4147209ad2e2d8212c8cb659db31815176e14c60d510ffc5676e151a52db0f3a85d54d5b60a6505d287e94136e0d7704bb90b94150a0c770f7187a44139a378cb56ddcb6c101242dab96dd6d6c136d52dbbe6d826dc85b70ae1264d5f36e2eaa0ab30404879d4b6b663c533bc8a2dca6ca5465064282ccc2cee6d550b058b5846fc26cc5061d85a341296160d043585bac1aa22e70adadc21242eaa1ee3061d828ec12960b4b05cd8296c139a0a4d35e285d343d221f9d063b82a1475c27ab3045e830f4179209070583879ec2ef608070bc382dec2dce6b02a32dc5e843dc6163b0fa582cac1336449b04db820444e821ef6ae2dd8a6cde36177b05bd8281c3f0e16e70f0b9fa6c3dee084b0baa879d466521ee3061d828ec2c76094b05a587d2c17360a5b04cd85a34c336519b054282b8418ee09b70f4885e24171216cd35e287e74149a0abd0afa85d9c2bee1e7b0483952d2a33746fd29b25866eaeaa0a6504db5fa6e18021ebd05bd87e1c194e16e70efe882f41446084d0f868230c2c820a210f9c58a6e2f424c9b3e4dc80ac16f6177b378d5326e136e449b2c4d9926e106a511aa24dc34243faa1708ac4dca5e41655689b8f5687bda91370bc9067885902a1371f0d0b205826ebc36178905c4826c480e56f1b842485acc160e08e70f8b8ac44197a165d0f2e9986a96375e1b04248c9747b3a761b0bc482e242ef60b0704738ac44197a451b8b94829a41791591b858685c343bfa0af50b205446e146a20cd04dd883249a315e1b8600827842fc21640bb0dc5b9c3c2e421ab30dcec441791461b8efe82bd4f3295a1b8559829cc166e080f1afa8f0b45d61421b8f5e9106c866a0cb30426831342e860c830efe5106e42da1ebcbc0dc23a46fa21f08b40dc30043d7a0bd906ec9806ee9ea1dfca00dc7af43d32099937f5dd80c3bf94feb85658332c6fa157eba239826b48fd7084b277594fac3d9e175f37758237aa7d708010b5e947ac17d217e90ff48206418ae0bb70b9782abc105e0a2f060e8a7ac2faa3ceaa8f5dda2cfdd61f0523b55fbae147e0c1d0f1f5bbae183a768aa775c21242eaa16b33cc19b08cf46a598b04038301c140e16070f3d835ec2ef608fb048382a1c130e1e6704cb857ec104e0d2704738da44108e0bc90b7887f745bfa08bd05da879a414ba165d2595833ca8ed70c0104249f32cd5560bc904838341c160e17070f83879ec1af6177b047d82bec13f6080704a38789c2ece0de7054b87d1c2c4e0b7b0b738791c192e178905c49662c2f620bb106389952cea963b810b2087884758208010baa99aac3dee083706df8247c1b3e16532ad585a543c6a57ab063787f943dc627ed051d836043d220b4b068c9e1f2af5717550f5e85accdb5608f904aa833cc15e6165d23bc877f43d060a3929015b6ae13720b5533599134aab57175505da85f94bf7216ef107087a54681a685d0b1a878cc1136091306898232c42521e3b0b7159aae183a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f131026509de3f6a0875063a87c0414fa6bb6ba3bc2deca8ef177b0f8b8f004de3578778baa82d94f2f56877a84d877f290ef084905bd8c2642ef60c3d058394f5ccdea0bc8a7dbc2124bc360b7b184c85dec107a0c3d2eeb5aedeab6e08e91a068363c1156094b0f4d82044147e17c30f465d6de16f66136aadbd4cdca36e20cd04dd8252c18b617552b1b96cdaa36f1755054283214f96e1faf067787b543d225637052d8596c16960acb0be5828ec15d60bd1057185be414f17cb78fc485d54150a0c850fd7833bc3d225637062d8296c12960b4b045585bac137617cb0b8d828ec17a20ae30f28827e43df216f919c185d22b66f0a850fd75acde2f866afb22035ccde2f86668aa99bc2734ca6e081d2a9b828fcd46e0ae1064e8363aaa6f0a8d2d8c594de826e45378fd69b75cc26e43d7249bc5dece26f0ca7289bd97ec6fd56137b91b83002826f0a3f271b85e843fa66236a71bc7f4ccc6e6236ab1bc7a4411996637851f82b842f86440706c75a8de147e17c3356b5c8de1bc21fe10b20588de2eaa084b0be199a2cb2f61e8d0b0e9fbac3f5e1e9b04cd9b3141b1e0bdd05428252c3e96440704e5822ac3fb61fcb101585f449dae0b7b0ba88598c2ef616a905059aeeaa7af32cd0b5958f5e2ef643d784738d9d4cbad5dd78583933eadbaf0b7b184c85dec107a65d7b3bd8da428baf17670473879ec2ef6090738ebc281cec8d51d7840087e242fa21fd1064885a4477394ed78fc48f0845bc21fd0b36bc7ffc3d9e1e5f20b382b7ad5af08010b5e9535c3f6a1e5f06c687a6c129609bb106687c14665154d7840085af43ffe456706f482fa42fd21fe9040c8595c176e1fb70f678273c2f9e1e2f069787cbc2d5e1fbd0b3e9b55c120a639729abc5d54150a0c8506a78caec2e9d6d578baa87c14d6ce49170b2598e5c9d2e1fd5155694e5c1b4a17a505678233c19320d15392b85b649f2e3621048382c1c3cf6177b0bc385b9c5c417257ba2b85dec2c8e0b4704dc82de42e224c57905687f42e8af0c010f5e82dec3f0e16e7312c8af0416720dd905ec859043bfa09c106e08324c4a214f978baa85b6418aa0bb50f138349c3cf6177b057387e1c5c415397ab4b85d52c72f1f890bc5828d4419a09bb06dd87eec12960b4b056582f2c1876083b0f5587f442fa216910ba48338c12a23c210b3153a5e2eaa46972b4bc5c3c13d27386a34bc23a4555a5c970ba787e243dc620ad061d8c0e4784235ecae4bc5d54113a51a71b1092c5c2ef60d270f8b8365cee2e083d04aa8358c1b1673073b8c828bc73a20b7105675dc5e2eaa389f19d1975ec17ba0a2f05b88e742962f16e70f0b8af04196670fb04598224c3e260a2f05c98b0b4159e0b710f849f4547722092aa48bc5d541096621704b4834d43e6a362104f48d2b44c4a0d07058385c3c1af6177b05328d0ec2f8e0ac72ff35885e2eaa7ce7059a822d4780226250b8b87c5c1af6177b0be382dec158e4ae714f585c3c11d234ad1a1d97f9e11f27ee705c296f9c455e78a1056785b64bbcd5be7855987acc521e358f19328cca4415a0b4d0fe85779e156622af19979a79c16660b930b0585a9418e23ed0b4f3c7e241976222905a5820a43c360914bf73c233c130a23a311579e284159e16d9178f87c9417260c711f2e52b9e3faa0a65155685c3c40563bc2be73c21242eaa55672eb387f5414ca1fa505d28aab42e1e08cf0567834544056167b05bd879ec2ef61e27058382ed418aa0a550ba782f242f922f8ab5b3c5d543d4a0ab50b5a901641096176532b35759eaace0a650b8791cf479d5556794f59959ea982170ea2b3c7ffc82ce17f7056f9091a92cf2509061d5c59e40565ec6a8b3c2f544d1a20cca0b3c7e242eaa0ab3051c95b1c19ca0ae50b7287b9413ca1ed705bb87ddc1b9e095f066f8277c3fbe164906d987ecc3e0a6fa7054282ebc3d2269b3053c828d411d60ceb04a582d2c3c9617cb34965be9e2d7a79a704de879d4c64e08013f6383634146a1e9b04cd8252c3e961e4b0fed87f2c2c761fd10be88338c19225a3506c05e69eb64e0ae1047499a9c106a5f26a8d3c241c160e1f070f3d85dec15f616170b738325ce50d66a784009529c3d36099b06cd8252c3e9608cb0f2587f2c2e5624510fe887c2419222354aa53c5af41b1a098d2b4390a1c12ea3cc90f259771c7cc2094b05c18b602be4f0a650b1a82c6c3e36094b0fa58792c13364286ad93c5d543d1e09e90bb29b49cc64f24610f258252c18762060b693d189c109669b30b5e9d71c1b1a098d04ba8c724166617330fc187df415b6094b051585eac2fd60d3b065887c645e914627841a9a6cc175e6c271e0087c5c3f4a177b050f82dec405623c2b613dce1c109217550b5987e94174a0a1f0b4f83454193247871015859ec16f61e7b0bbd8251c3d8e1e2705838591c3e2e0bb5062a829542caa09b905e4833cc2ef21eb11da65771e2d7a17f5370194a1aeb8f16bd0f4d8266c1b36094b0fa58232c15b6163b0b5d87df4541216e2bf63c79d456515ec7864e9101c430276c794e68f002ad8f08010fc49091c10620c310518858c43c6217970bdb85ddc19ee1df706078243c2c020b01062487924918e08093463c7c1485b548c78baa826dc13d217650f8293a1c2f42084b1194882b41b1a098d0f3a827342d7a1ee3257d830ec7cc2094b05c18310c13960d6b0b759d454c3f555479e0082c5c3e2e0c970f3d85dec15f608070f839d91ac28f0c0127bd87af2fc8f1ed90b205791e16c672b306d15391e40567647864e939eaac8f0bdd05f65991e2ef60b46a323c7c24111208010fc487cc411622108a923d940cacf67b86a123c20043e0a27ed12309a11c4652798706c68263412ea08a106c05a11e146a20cd04dd87eec12960acb05e587a6c3d561fd104c685a4419222610a3c3c3274880d7b87860082124405676873a035ce1ed30e202b31c3c59ec16f60cfb0f3d85dec15f616170f8b87b9ce50d458793f689182f30f6e872cc3cc70c68196987860082124133a) (ReplayFast.packedGroup 6 0x1f0504748212c14ca1635058d87c6c1136094b0fa58232c3c960b2b04158df44f036088904d693a7e10021fd10be887d0446a9469f840087e24a93e0c3105188203c3c1e09b7324d87c14b93f08e9264f5b27e1b5a68c6a64fc299480de0b08aa4fd447c2faa1fd5041a87b5414ca1e4f052782e3c83de08010baa826b4863e0a8506429947c111e0c8f34d987a4492c60a510b7c8e754168220d8a18fdb47cfa3f177b05bd9d7bada3f0d2704738ac448a3e0cbcb28fd22bca95d451f842485d542d6665d71b488262c7fe5511f8b5e82acc903e0de305f18793c3e0a08e9350f8df443c96094b045d834cad43f09ad32d78252c3c9608ab069982aec3e9646aeb60fc7e246792275115e8836341352099b0ba487d2ca109481f8b5e82accd3de1f23065f8293c3e0a08e92af799fbce7de1fbeb3f7c36b419c6163b1cbe87d2c6792277cb9f7c5d5410962975378d82fbc2ef60c8524679d7bec26e7136aaf7cdf443c96094b061d826b419c569efba7782e3c3e0a084b2b779fbba83df4f8f0bc75fbbe8c9e5eef84d68c70c415a76ef9a069475aaddf17a12327891842f1e09ad18e482cccdaaa6f1b0fc785dec91c20ca70b739933ca01d74efa5b787c14c9df78ef1be8513bed6de0ca6bc77c26b44fd958efa3d785dec194e16e72fb79fa6cc99e0af5062657dbe18020b7b0fc38329c2dce65fb0b209933cf71e1f38b5b7c5dec8f5d4b6f8f829aebae6df1f890ba487c44684209d10b5685d42dadf08010fc48212c52ea406f2cc7822243e120ac10fa085cc488de094b0455835ac15b617490b5c826a413a217cb0fe5820ac18560b4b0fa58232c15960ceb0f0d82aec1136093b0b9982cccdbd264911144511be3f120bcb32d7827442d5a09a90ba899c0c2e91406f849587cacebd2094b056587aec2e6669e927c451ebe10920b0704739f3ead75f08e93ed752ebe10021f890fe485cc446aa09d0bed7c26b4bb5f65af04a58792ceb5f08ab2ad7c82b4a3ad65af840087e241796092b0fe885f4411121f090fe487d042e4209a91e305babe12560b2b04a587d2ccd5f08ab2357c7f2ca3ad7aaf861d824ec12960acb0615945daa55f16ad06a88c5442fa17caf860087af414ea16750bc6858faa95f17550542832141b5e09ad0f489315a915f24e110708c544a3ad60af862694b3c10997f2f860087af418320a190b0c878642f6e0dcf045787abc19fa1f0f0f82823a4c29e5e2f2a979d4bc2eaa0c8536c75d4be1096692eaa97c212c925e692f2cc79ef3c199d692fa3278df42925f412f06679193c6fa2598ea097c5d54162a4658af17c5d542f425dcf21e79b63c1096598f06428333cf79e1e350b8a82c546d22177b0fc387f1c1ace0a17059c82e34d05e162f18ae9a8142d9d682f842485acc6a9a0bc90fee832f42ece1e7b0ba382c5c100a0cf304349c2643fd97bcfb5e798f5c1b8d6bcf84628d3342c260b312bfb85cca879f0d2326e79b73abb9f664f06175b73e613a0b38a6e7c5d54150a0c8505a787d3c135a31511c4e5a73e15e20b89100687c92a39f0c4d04269bb3c14421683343b5bb3e180242cf0b9c836842c8166cfa5c782ab463920c3b3cec85ccc12964b4ea967c3004899e1ebca167c7af4c99e0c4d042685ce415ea54cf8461877f2c99f7a9d0f5e5133e121a461abc67d553cea9e74913b235233e2eaa0b7b0bbd9975c6d220955128557d3ede36177b05bd9eeeaee9f08792ac782262ce9f08d505d2831943bf23df5066c52d3e14a6085327c454d3e16f6634f8fc385b9cda9d7d4f8f1e879a2ba9f1f3104445b53e11726147065c5d53e883216b2aaa7c2124162e0c970f3d82bec2ece1f0738a7c32f4921e0abcb0a7c29943e1d414f84d882aa2fc9f0c0105c49acb49c9f1ea1061c5d93e193a178eab27c7ab4b10d664f852b9d63a8c9f1e4b06658252c15960c3b045d8376c1666173332488d7c2b89f084b2d0d8d7d418760a3b0b1d8252c16961f4b0f2585cec16760b2b055d8e2c4166632f50b995be3e92ce0ce2a7c7c7ab482cd778f8b6c85d5418aa08a4a3c7cff34160d7b8f86d082132b71f0bdd0f0682fb2971f0aad0f715ce3e15b61edb04a587d2c12560aab15e45b63e3e9e084b14ba5d63e3d5a6ad6aac7c200414f208c1043c5e63ecc8e0b78acc7c2acc991e75770b999fa8412261673340c82eec3f76094b0fa582b2c1256174b0f559191ab51f1ead2c439059a951f16bd06be82df4196e1e0f28219323c3c9d6c8faa2e85cca991f08bb0f5d8d16c12960acb06b48792c3e564518a447c7e24156608bb065d82aec3d76094b05a587d2c159608ab04f58206c18f61f1b0f958bac4ca1e167306ca8214c2c6a08150ba4859c41612477b05125943e3f120913060a857cc10ba6f8ca487c79747c41710f842485acc1b3a0b9d0497833fc2dfe09ef0b3787cf44e226c0ea307c5d5416ca6afb1e0082c5c192e1e7b057d8201c3e0e7876ae07c204410ad6c0f8baa85d94d8e5740f842485acc160e08e71b1083674173a173ca407c5d542eca63f6a807c30043d7a0c4d2c8d82132bfef24e118a8883846fa275f6abfbc22ec445247f784a58792c6fa15bf78baa827a42eca0b88b9fbdd9ec180153f785ee9a58ac7ef64f7357d50fde13765e58befbc5dec11ce1f171e008e7aaebef1f890be88f08414a2174935bb8d084863220d8b8fbc30043d7a08a7055385a9c3cf608fb057d859ec15ce160706238590417121ea13d4e822e2e5ef0bcb18a898bde12960adb218c5f3de155644f710705b3de2d660bcf0497826bc8f1964f7bb3b85d5289ef2031218c5e3de2d7a25a10b7c87ff418f170f78fc488384681a0bd1054885d24172a45db0b75895843dd5677790708d0328eef080106c08e7b42dc16b77840087e243db60ddb0fa582b2c15560ccb0ba48d0841b017577856d87b6c1bb6094b0fa582b2c12560aab06659191aa2ef1fd10be882a4411223f9caf3bc200484ee16bca73bc5ad4ecef09b51e0082c5c3e2e1e7b0bbd8229ca26d4a778b59832cc1166))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3418bd0979db06830c1d0afb7f506183a08dedea0c2cdc196e5886cea0c5d7da001ed418424832241362217505f67d5064eea08bcdaa0c5acc19e676350bee91a734a837a352cc57150618020c4d0510832e372830c01066183134109a08b9065c8368414421640d8a0cc725e08266cec8a0c229cc135e1418600821242cf60907244d7f90610921ed90678822e41792478f326773906180208490b3d8241c15ce64cf36a78211c11f6160738767e906108e08fb0b0376906193a7b18cd20d161da001ea4185558d034a57dca41b78d85dec140e78ced920c24243c8a1671040a8c88344830c3b049d8252c159608ab06159788b388327ed1b2eb400358831fad6620d51dc18021ebd05bd8329c2dce64cf04268313411ea0cf5343b6e1066fa256beec20dbdec197198418fc385b9c6fd664cf37bd621066cba76eef820c2acc3ffe7fd325c7878741876165304a5878cc137609130b3983654eaf5af818baa85ad4aa8d8f8185bd9db1ce77db7818baabac04171616b504da8f00418960a4b058b85c5c3e2e0c970f3d835ec2ef60afb040385e1c114e0d8705bd85b9c3e0e09ad6ec06f606b93e09b6eec0c5af41566f68106f182f8c10e60c730f0787abc3d7e0c7d05d9858cc11760abb0b5d8252c3e9608cb0f25822ac3fb61fcb0b1d8366c3e0a340d253995afc18fe17a11be88793cc99e178936a7822e47c827e4efb40c20043f12e2810618828c42c621e3106a485edc19ee080f0b0082c0418925dbb0f829727c405609b6e940c2a642d326feaf140c5af41566c8810f91829cc115e0cbf0fb1830ec2c76094b0fa58792c11560abb0f828d034db7e1fbf74408293cbc366c2335969a02bd1030a651be89717b91031f0560408373c12be4e470f47823a414ca593ee040f40042f42424713f68c7246fa26cf77b80858fc3f5a7caefb80e5c042f1e725f327b65c061802178905c4929ed360237eb326782084b5999b01bc698247bd6031755215f82024a37e09ad5480bb8042f6e0dcf045787c15a00217a1212389fb46cba1765272fb340610021f890baa8212dd2020c85054287d3c169e3151107087a44681a42ff0f717a406f4b26d1ed480c30043d7a0a750b3a833dc12be0cbf0f829091da002163f0bd087eb489de178ccf00d9ddcbbbdee01855995dfdac020a730f829b6fcc2b9d6018f829ddfcc60657ff157ab40030c038c0123bf9597c100252af0be88594412a29c0104a5830ec2dc65e5906dd87eec16960acb13f68372c3d56b000ce00c20043c9609cb0455ac003180308010fc5828d4419a57fd2957826ec1b761fbb04a582d2c15960bcb06e587aac2fa2165104a8ac006e6de0d80e800c9fb4effe0a351066826ec3f76094b056582f2c3d5651d6bbffd661cc2bd57ff8bd093dfc55ea4e5904e69cffca48e4486b9ffd27fc17aa0a351066826ec2f76094b0465823ac1876176b34ff87a44c2fe6518b4ffc7eb47bb949ff840087eb47bba6f7f0f488c54441c21ee31a06830ec14760bd104a582d2c12420b9b052d91ddc149a62ff8ba08233285ff0bd1051d824843ca20b4b23bb9d9fc2e9164ff84008f774defe72f706a888384e1ee340d059097dfc17a17f7f859091ddabeff094123bb5bdfe4b5a1754a7bfcabd48f7d777f854696a3aaeff1f053e4d9cdfa8eff0bcb06158252c1596093b222f5cdfe2eaa176539df85d54f2fe1edf2bcf9abec150a4bb2aabfc226c11961e3b0f715e5fed77e497f2fa787efa92ff7bbf2d3f8212cdcfd617f8f489258c14f216f906715b9fe63925f4f333f5d9fe16820a153c3e599fe16666d55398a836fab4ff1fd5041a87b54e0fe4b1b040085d54c2be27ed29238f774190a496334d985bbc1242587f8b7c8360416827becb83fc5d54890e58ef064282e943f4a16ef2abd8247cd6de2180b3dfd857c8f7f27ed1b2e5eefe100265bf0fc45aefe151a6dbf2d475cefe1092167b151e8c2643cf60a6932115b6fe2d7a0ab30f918203cab8965bf8618828c42c621e31201f5a6fe190a0daea4dfc212cb30971bf868c83602a37f16bd05598378c17c61f05355f820d4135a7bbcab5fc22ec1576094b0fa58792ccd5d6abf84d697262957f0a6305ca85fe2a57f1fcb05559475a857f16bd0559908fc3d4a7b3f06f1831cc3c1e5f3f0f275e2fe3c96174b18768252c3e961671049582aacba9e3220af9fc5d541aca0c9f042585ccc951e47f7045d5ecfe3e0a09ad0b5e82accaa7e1f2304078293c19c65bdf0474830ec4a125c5eaa9fdc4fc16ee1e8f0474964fecf3e0b1b23fb9a17ae27f5a3f271f8212c2eaa0d6505478c724d91d4e3f8474998fcac7f64ef30af598fe8abe37d1151688332b47f08010fc4830c4146209b7324d9727a847f08010fc496e7c195a7edf0bd09bf7c18620a310b18878c41a9217b7067b8203c3c1e403f8b0082c0418925dbab7efd6f7ccfbe1e8f05708abd2cfbf43df0f2782b84a6055bdf8b5e82acc3e460a4f0f829be3c6fa143df8f829077ce4bd5ddf840087e2414c620e118a88354492c60bd10b48832442e92477705ca82c84ff3141df93f68df42fdbf1f05040087e24b5be0c31051883524101e1e0f264d56b7e15665b5f2caf831cc3c9e08e9226f820d4cb5e094b0f2587eb418fe6eaf246f5137ea6061ee31994825d472f948df8400996bc11121f0904a593a7c11561fcb360f87d2c1b02099b055082632f6bf7aaf0f7156d7e2d7a0ab30f91829cc149e0ce30474830ec1276094b05658792c11560c2b28eb5157e419a200932d75657eecbe1fd5041a9857c3f5a579eb0afc9fb4eb5e094b05e58c70ca3ad4e5f8fd6830baecbf525f392f5597e681a08ab0f558252c15960c3b0fdd91c12e4bf1fad20f75497e11d21fad2bcf976baf8bf339d05d75717e2c76093b0fa582b2c16560c2b27cf5117e87ee16e2bc2fc2b9c108e6d4eb42fc2c6c3e36089b04a587d2c11961e4b0595820ac9f3f1f09274f82222af3f66d70baf59e7e3f120ab30b728ed72b73f7f2f234f87e2415660ae50b7282ddc3d1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb051d8596c15c6563706e682933212339ad7b88aec434123080105e5823ac1876389d05e882b8c14a216f923bb82d0418f1f711a18c82b6c3db67cf7397b8252c3e960b1b05dda7f8376239b116d88d8bdc17959b11a18c9f3dcebee0adb0b6d87b6c1bb6094b05a587d2c15960b1b062d830ec3dd60b6b0bcd8332d5fc1ad118fc482acdb222a7e1052682e542f2a17490b3985a4410ba0cccfc88c7eb5722364f7218f764461aa20a6305e885a4503c291110fc47c4462ef60b470bf3bf843222308ab06b585bac2e920ab9255f7f8462eaa1fad29eb8ac44112a503cd708c5d54190a0a856b08ad84689ee0aaaeb08c5af588220daf0be1a0844179617cb06158252c16960acb0f48835ac15b60ceb049d85ae415c60c7904c187ff43ef98211840087a4417a21fd1049091ddc16824319056d87b6c12961f4b047582dac2d720c78e208c5f0c863272f73afb82b6c2db61edb06ed8252c16961f4b056582c6c18b60c3b0f7582dac2f360bbb0665abf853fc3bde174f0858d35fc31f89055ca9f84172a17490b4882f4413f20ae2d3f0c20043f12163559f0879441aa20a510ba4829341b021e290ba0950d367c3080105e88820419227f7ed1f0c7a4415c678f705e87f78614c60ae2def0c7e243eaa0b950ba482a45cbc20bd1067c827e414f231d50571797862f960c2b05a582b2c19d6093b053c82be415c5e9e18fc482acc2c2a0a150b3985d2418c61e5105e885ee4f83281e1991482b8bfdc308490baa833a42dd20bc8f770c21242eaa1fff042585f0c863209c30bdf82b6c2db61edb06ed8252c16961f4b056582f2c2f5608eb0bf582c6c18761eeb055582dac17760ccb1a06a95841bde75f773b0879bc15720a8557b082e242f12a8e16fb082e543d2a29210fcf85f2415e20bc9227a9ec0c160da8e1840087e64164208b906c085e1c3c8209410f3d82f45c2821e510be48a483bec3208119c1879445241af6184038581c3cf608fb0b3d82b9c108efd60f3b0f6d8452420b950b1a8585576c32129057176d8615220a1505e8858d419f20a78c5b0c2acc3fca16350bca87a542ce663e904898f2243c89fd618fff822e41972d8410fcc9006c3f3e171f0f4a858d453021fe510948f5034ac31755047c83214a69e177b0583b45842f1208070b03879ec11f6167b3c2f74586109217550fff82cc5b7421e6f04d882f242d521e551490a998419320cb90bc38211c3cf608fb0b039aecb4cc30801055987ffc2e3ee7a1040a87e7c2c6a0d950b39977a412261f1905a0b6c8324c3c0610f5e78987b8c209b1042485d5417921e557230771863ffe09070583879ec2ef60807360785efdff42a5410f3f7918618021ebd0fffafe842de20cf10f3f82ec42c82e141067d879ec15f617870f73bfe842f7e64cf6030dc10cc8320cb8ffd0c3074937dbfa18fff82e24100e1e7b0543b39042f7e49bf060e879fc15a27d4ef3d0c5b6415e269cf05c4826147ada0806edd0c36e52142340d055987ffd9d420cc3218c8270c15b61edb04ed8376c12961f4b046582b2c179617ab047585fac16360b6b05dd82fac199616b929a785dec160e81a10b1ab06842e3eb1a105488a484b0f6099513446c68610020bd10fe887ee4124271bee0d0c2e14ee9d81a1842487ffc3fca0a150b8f8a4843d627c72e750c7ffc68fa557f5350858d43fca17b10b8f69a8610921ebd0fff85a54f6be24610bdfb39043cf608070bc38229c1712704374509933c3bfa0cb9045c9b53c2d0616d904bd82dec189a1f8d0fcf835ec2ef609950fa382c1c2c8e29210f5c85f2417920869061685813d1430c010f7382bec19f60bb104d8bf9042c8190a1845582aac12961f4b061d87b6c86321ee2ef90c5af43ffa1678f790c3004189a084d061098c53ee430c010b539c7dc15f608210623832e38e4316912a3d61c86aafe1634fd90d1efd0c01bb219f209393bb64308151a108b1f3d6430c010b508268416598b2184f182ffdee81b3218fffad484127e0b3f0be185d557a42164b42106f4862eaa084b33459fbad5f024407049a9175d1841b5218fffa94843bee8e210bfb694863ffe91211a96a648411fe8e210f7f664863ffe892115cebb885a24189218fffaf8844aa2d121c710857fb22431fff06f7827bd1c41c1218fff87bfc2bfef740df10c23fc15fe255104f77b88611fe0aff1cd6827bb1c43b6217b10c5f0d7a81b621c310833942eee09cf06ef820fdee818621cfa0be7055f0217c3721093964100217550b5e9175c890e09357a10a30855842ec2105f485fa43fd21ecf042594d5bd843dac15bc06b0862d7a0b7d45606308710421754fa10c5d542d7a097d4410bcb03c84317550472a108388431e4b752061086c70e51a738eb85dec3e2ecdc12cc587935478188218542830043d7a16b336119e60d4a827a3504038301c140e1e7b06bd85dec3cce09970b7d857ecde36e3c127dd879cc2fbab541045eacb0411a20a2d0f2e85bc42c8256470fc89f4ac17620a6d2bbd85883c7830a5d1ee668f061802638728d39c75c2ef61f174ae0acb044d06cdc184038781c3cf60afb0573a17032b830c3d041ea5305c5821788c2e0c345ce50df9c18bd0b9b05d38299c1d1a08f003d38317550bb2880ac2cf6097b05bd923843cf60d7b0bbd8201c2ece168704b382c1c9f760bdd045eacb042de236e104c4828b42cdaed40f360e6b042e5e0aaf051785f0c183a758eed60ff505fe819ac1d560bf5050181aac1f960bfd051583754b40607cb06ca9680c0d960c2124160e08e77aa078b062d66080706038281c3cf60d7b0bbd8219c162e1667378d831b419e60d3d0f8987db3298308490f5e826c417620bc9048382c1c3e0e1e7b0bbd82bec2e4e0a670b0b8319c192e4a7706369edec1a061ef4c060c5f0d6f01ff418be19059d0682f740cfa0c5c8c181e1f2f04ef85ffdee839a411b5682b6c3db60ddb04a587d2c15960bcb05558332c48c276eef5a0c252c3e960acb05e582aac199676eee9a0c5acd5f020cf351a0d7eec3e2d) (ReplayFast.packedGroup 6 0xde94278733c61002406f2327ade04f03637d147388247514e20dbec278c20042eaa16bd05f485fa43fd208190be787ef42cfa54c1041785ad41b5a0ae1310b703c6151a1f1d77b8ac9c56f01df71b267b30c46fd5ef7184d6af5035ee3c77106f48295c10ee1fcf0f87a39c56f021e9d061771dc7e6e20b9705ebaf5043f2e0cad06d6820dc3d3a4fb724077cdc75ae2ed710bda82bdc1b1e9d710f4ea0dc62eaa176504089a5ede7619d719d4e99a2bdae3e5717cb86b5c6100216bd05f485fa43fd208190fdba19c3cae38e716d38b15c62eaa176506db7e5c6180208494f38824c41a621fb706dba39c413ee1e9d04c48201c140e1e7b0bbd82c5c11ce3c016f38c7eb4ea9d9e71db38bb9c76f02f6713b27a39c61b5a49befb38c2a3574e1b671840085af52ce30be90bf487fa4103286718be7afec42e1dba71cd38ade03b4e3da415bc0669c63d3a7b18f538c2decc26e9840e538c7c756f018a7186b89b5bc1b01b271840085d542d7a1fff06f482fa42fd21fe9040c8315c176e17cf0f17834bc3e5e082f543885c3c14ca54c10b5a8f0043e2e177b05bd87eb4c26e1f1d5c886a1c62eaa08090f4eafec43d4a1fa5046782045e762460f059a8312d8f61bfb1d7d885d53bf6317550404b3ec55f63176514f573ec62eaa1ea505d287e94159e08cf062a9c59d8f6317550b59859ec16f61e7b0bbd8789c3e2e3c011bd162ec6193ab780f9d8c20443d3a4486e9d8c7af416f60a070fc387f1c2dce3d0d7ad8b61043de20dd90b218e34475921688fad8c7af416f61f870b738f435b0821dfd06ec8d603f3630cc30be182b0c193a96b10408880ac3dee0837051f831fc3f7e175f05bd90c642ef60adb0f6d8376cda3e094b0fa582b2c195a0bcb05558332d766196b1ea58832b5f5621e5f0befa22c3f563530371586eac61baa340d045585aac129608cb047585dacca31b2b186a88298d44820ae2f158c20042d7a88b10fda821d418ea0dd7047b87cfc3e021faf0582bd2c71a622a5d2b1b752c618026d1f47c085dec140e0b870fc385b9ca69e5bf70bc4822e5b082bb20c458c7c15ee624319056d87b6c12961f4b0b6582f2c11d60aab7798b9cc55e61ef31db98820035e63f911063787bdd0fa1f731fc8887efb6e630a01068085b846021e7318fc482acc15ca09e53e2f7ecc611f2a550dd98c5e843e0a76eecd98d121c2f421f054ea072cc66d5a2a5105e57ccc7a8629630d998d077dea61d3318f828914326631f057ba078cc63c960d4b0ba58252c16961f4b049585fac18360aab16b6ac9031a63340d2adb7d4c63dee9d40da98c7bdc1b5a8e20ca98dd1dc4055e5318beb82bdc3cbe1f3f1d4ea67058681d93186d6bdd03326317550542832641a2a798f1bf57c4c6135a31c37de8744c661320c3d1eae784c62ef6740f23d7704c6926e740ec098c7c1411d24f9edf18c201df4a21606cf18c36b5dc630c9d47106b8c62f86758ee718c21242d66740f368f8367415799631c018b68c46fa21e4b04a582f2c1876a3e0ed18c5af500621e913d5782b8c3fa2098305e585f2c3efa094b05a587ff5be420d6b05cd826ec14b634ad1e8e85ae39863d2810f5e630c73062f431ea1890c64ac7dd431856d87b6c1bb6094b0fa582b2c17960aab0665b00c3306316d505ea820d4419a2e1d05dd87eec3e960acb0ba587aad806337d128eb600c611d60ceb04a582d2c3c9617cb1be8945db9fa3080952e885dbc160a084b04d6b954521420a8d43e8cd035f7a31e9151e8baf443f8667bef5e8e574412960adb04dd90c64415ad29174f0af7850e41a3d1840087b5418ca95d104a58792c1ad60adb218c956bcd36649630490961fc2d7195d185e5a8245a521a5d186dc826b414721e4d69a882a7c3e0ae5517ba08212dada21fa56f68823e583a2a5515b088d03383a331c368008c724681adcd0ef68c207cf9ee72f71a06b3b47362275f713f6aab443dc5d6d186618c70c4fdad00118e48d0343f4adcd1040fa6b463dc672f75568c30ec14761e3b04a582d2c11960d6b0b7582e6c13760a5b044d82ae55a21dcd18fc485d5411f284d10b54879542e92169162688597d6282427b0f71713462db269cec268c7eb41092eb5105e48241c1a0e17070f3d835ec11f608070ffd85f1c2f4e096706d396fdcef1e164d0b2fac504a7ee177f0ff88594c3c4273f77590878cc8eee0ba3046e8244c192216e338d18265484f5eb5192718301c1af616670f2e826c43ed9d351bea687b1c138e1e7b06bd859ec120e0c073c3b77546180208070b03879ec11f6167b042382a9c1172c5413f237954716420a7ed2a8c30043d7a1e4d76c8bf94414ea16750feb834fc157e09bf0fc68229c194e1e7b0bbd82c5c780281518fd69b47bfca30c010424ba9441a220b1106e4822dc3d6e175706ab9b03c2ef60b470bf387c5c7802fe10fd28c79ec11f60ae70423a4983d4a3ca510fd69c43b94a3b2510bf78207df221b251ed88a89441ade176f7c88689462eaa1ebd05b1a76442ef60b07064382d1c118e08e70bf387c5d7722b61143c8822d414963c01047e8368c863216db05a58372c109209cd0fd6bbe442d520bc967c887de5e7220d29045485e243e7a16070496927f3df231f89639085d239f23d7915bc8879743e79b791859e9053baf23084904bc834a41972fa410bc461e4610921fad38a76ee463d7a16b3055185a8c3d4609a341c8bce462eaa0b35045a858143ef208510b8882f43072308490fd690fb484b20bc8cec8dbe641801ed918b77831bc10fe0bbf0b1f830dc14fe534f0bbd82c1c1a4e1f171e00827356c22db11218c820043f1208490baa82b6c2db61edb06ed8252c16961f4b05658316c1756179b066582934a3aeca910b68825042d220d810ba4834842d520bc90f8a82ed42d2a09550fd482374d775ca91840082f44124262ff06c074a4610020bd10fe8824848eee0b410ba0b1244129608eb062d830ec18f25637057185ae41b9a1f6b052682b2c10b5c49186b582e6c2d720c79067582bac1696)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96a90b87829942c3a1f0547c465aa62eaa08090f82836b52c92bfb10f5287b543f4a08cf7154a3324166a0c4b63d8b7ec440567752f154c5d54150a3f3ae154c5d542d7a0ab30fffb7ca413c60de305f1831cc196e16b70f078343c3d5e1ebf057f857fdd1521e4f04f487c141b5a9548f454c29942c3a3b092821822ec15761ebb04a587d2c15961e4b0fe587cac1b5a8130ef94c5af415661fff5194829cc166e1f3704078283c115e0cbf047f82ffc1b7a087d04d985ecc3dfeb3290527829942c3a1f052e276cca62eaa09e90f82836b54c91a329ca94bd4a55a52dd290b1bbf8a3ba531fff4294824ddfc51ad298fff8337d0a520adefa94c7ffc3bee85290bfb654a62c3a0dad0570b49255c6185298baaaa8a5925209e90fcb826dc3d1efe28e494c7c1522521f9704db87a3db2619129df14ab8a410620b970fbbbf8a63d5a9330df14c30442f2e1ed70f56a69035c53fa292b27b58a419ee095f6c98758a7cc520dcf4f18798a7b26217b7344dba8a4b51dfa29855b8243c3fbe1ead72a87a8a6103a8e20d514c5d543dee08370bc7821fc13ee0c2f0b1f829fc3ebe0c370baf827a43e0abfc95c14832d5885294290656bd4c5889249feca14f69c4103a95316520710a7a09216ad327fa18037053d029641487a951762081d5814720a7dae2081d272cac0a72a624486e814c32b5ea6217a1272c9121d2f92081d76b86ff2678021f170bbd82dec4056af80e7e4c2e943f4a202b06cfb4ec4123d97c9863282e943f4a0d9f048f821242d66f5c906ce82e742c6e1df70f17824fc11fe0aff0425a0f24177e17c34d2060f27d4e2177b0473ab724109e08e97a186b7262eaa09e90f4e822f3eb93175549248212da492eac904b4827a593921ef7063f87efc105e0a3f54e4fd0c42f1dc9c9840085af42f86cec905f485fa43fd2081905db85cbc155e1fbd0b3e85c3ddd93161d05709245b9d9316bd7364835f43c1e1e4f0532b0923cd93c6c959248363b8d93bac936df85874149dbac9a7c785874136e9a40f564c20042d7aa6494a648260417d217e90ff482064176e0aaf0fde859f4105e17c346648202414ca161d4278633262e1e96492eb385e84c42d94c9cea487bdc18fe0a3f606482075d192b3314d9885e3bd193431904e182b6c3db6094b0fa5830ec1556c7491a06bd0c38193fd49218c8270c15b61edb06ed8252c3e960acb061d82aac1996340d63a4829946fa265aee3a4c5d542f1ef9b1068ab2d242ef60b7b1015b4ec3969317550b598349c3e2e0bb5062a859542dde0cf30579aed83fa9398095bc082994ec9d9d498b5e82acc2f86994906be8378c17c61e0f4aa4f29242c6608bb055d8adf412961f4b05b0b1083329308010b5eb05243f6a0875063a823dc3e020a7d5b8487f54ab6dc149c7248202414ca161d4738820043f120c3105189b27b1c939a4104dbb9924103ab530cb24c20756c41e649864ebb8034c9316bd0f3e825f43f7e17c336df820742c3ab621052772926103a161d47108793b6493161d399b74927ec420836c924fa9c42ef608e75e2470926a08608bb1284ae10378931fad0f8eb38c338931e9159587b126b93e4319186482c2318930c3b23fb9eabb68931fff0bdf87ab58241e44984d6823a4ac7dc44984d6a710308931ebd326783134109a08b90fba9533b50930a1d1be89e06ce71e4baf1336741262d5afb20c824d3fac1bb5e0498baa87cf41b6a173cc024c2044136dff8984088263b7f130801050e901bc8c9e781b1be8a29c31f138f094c047de27e222b7898f5e8329c2dce37eb326785a6476ea084cfdc4c5d54116a0a4b1e0082c5c3cf6178704a38379cbc8e1f78e9c4c30042eaa1ebd04d6be62414ea167505c7827a5e2620811043782a142eca1fad0bc68229c194e1e7b0bbd82c5c78026d1efcc4c7eb42eaafe8904f485d541022ac41051c9dffde262176505a7b3404150a0c4b05259b3dbfd1317550f879dffde26217a10447ab104150a0db5055ab04c3ad130c0104248310414820931069882b242d920b970fdb82c3c2f0208c97f8482075c512d2898474826b5e861e2898baa836dc13d24e594e448d034135a31c2ce44e82241312080706038281c2c0e1e7b06bd85dec11f60a47057382c5c2bf60d4705f38211c780208116444d933c3c9af13105c8829dd24c209b97f08682262eaa0a857898829dbfe1317556804836dd8ae209e957b8826d5f8118f098baa87ad57411b709840085d542d7a1fff0bda87ed410ea0c7506eb85f5c11ee0af70fe78357c127e0b3f045f85afc3e020a7d728482ad43d6a09e91b108363c160e177b05bdb5424151a553717ac9d7bbaa130a3f0b0ea75c3ca1317555084828fc753a9d710b0e820741b1ed109272cb0d04880eb3210442ab823a21317550b5ab94c55f01a109cb04820759c120d8f0baa826b506e20a855704d65ec3f5dce09850e878fdec131fad2470984dd988196098baaa6024136a0cb504d68c70d1a61ba09f7b8820042d7ae2090474a482417d217e90ff4826b4a6ad9209e538b33c3c413ee71040085af41bd29670fe04c300410920931069882e5c3f6e0af74738827dda0120db70f4e82624100e0a070f3d85dec162e08e76f38660275ee208090474b8024172e1fb7057bb40268c9e37d12f7778026100216bd5e7885ed43f6a0875063a85df41bae1fcf048087c042f7a0a7d4eb882a3583e28bf104cf954dc2eaa1e65753885dec3e2e3c014ef890c7b17e3edf10fc4826b4d78a31c3148787b8c2d221e3b0ba48232c132a3f66cef8c32b4a66dedf18fc482acc2ce609bb0fdd8252c1596092b0bd58316c11761eab0b998daf43c7e0b1d44f887c246c723688c4f8c5e8419c209ad2b1b87c6493d22f595c88707c6b632f2f1042983654166608bb055d87aecd0ba094b0fa582b2c115609bb0b1d87cadd5e20ce104d69223c53827271166e7abc63f1222290f84820a46d11f2f18baa8267dc5e21e65229b78bc62eaa16b51e0087c5c2ef6ea70de78f03c5d9e2564f041b7b3c799e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f17053285dec2f1e0b7b67e47c7678ad2d1d8d8ecf836534b1d1d98baaa0764156a09e967ac85e3b03b30a390baa87f4d41b285290bc785d9419864319056d87b6c1bb6094b0fa582b2c17960aab0665826b4681a51d77de885e8571d23ddd662c85bbb65b387190f48a08652142a3d175e870b66109217550fff82d7c1a7e173f0b1f8212da5120b8f04f4820442eca1fad3e578229c194e0aa70f3d85dec11f60907058b8239c562216071e00832f4b7ee451b0bc4783676eb280d8d06ceb105a2626136c06cc23a410969f5957ac77d66156acf58cfacc26b570b237acd7acc26b5e3d1cf598baa87ad4fa3eaf98dbacc5d542d7a0ab306f182f8c2fc6083f057faf5657cb208e90f5a826d4150a0b6f04d6a312410961fad0f718330c90ee47af309bb2e637ab317550f52835943cca0c9f052f8212c3d2a08e904d6aa5646fa21e4b06a58252c169608bb060d824cc2c120a24d4acfb865f8326eaf05e585f2c12960b4b04558206c3fd6b24116b6b76a37cb308e90425a19646c42ae191e0087c5c135a0a65612485dec19860b7b309ba1e630cb30b070bbd82dec2dcea798cd2cf2964197e1ebf47cc729662eaaf459041f82bfc3fde0c85562c984dc16f6177b058387c5c6c429c599e00bb1663f5a4876d62cfc1655881cc59d70c9db1ca69df4598b5e82acd1f321f230f82823a4109609ad0571ae1661876093b04a582b2c3c9608ab0615b00c3e0b31755055a8d884160e177b05bd85b9cc99e634effccdb654c99dbf99842485acc1b3a0b9d70246be662eaa0db53a0763e663e0a08e904d6a30c3af331f790bbc82a641721a799b09b9933d0f331fad45cc7ee6690ee47af0bbd8329c2dce64cf305772e662ef6d368c5ccc30043d7a1f87065385b9ca39de399860087af43ffe0c19050c878643cae087705e7824bc165e0caf04d78212dd7520c2f0f8e85d549cbeb9990bb2b37a37333175568cc82e2c136a0a4b0625baea4185eade9367b746663fa6084b75d4830bc3e0a0a390baab026518321735064282a143e9e0b4f4d4c8330d15320a650fd282e94c29e0ccf0b6782044d83a1f38cd4cf15a4135ad0010bd0b340315330cc3218c82b6c3db609db06ed8252c3e9608cb056582f2c125617eb058d821ec15560bbb05f58332c681a8b61066791ebc2ef61f8706e38359c3e721f45046285e8410220b310f878242550920c710b17879b4b71dc0998baa827a59bd1ff1986d6b4cc59662bd40cf8cc5a0c3bf9ef1984f4b30635e339d41051c9bdfc41c2340d4f00927fc106abb18d38cc283d2661c7198f9ba4cc30e33262d34df85d53763316d505ea883345c3a09bb05dd85eec3f76094b0fa58232c159608eb062d85d2c2ed61f9b0f55ad464a3aded1986008212412620d3106c4836db6a331755064282a150a320daf0b5c8ce730a3308014b0cb6864d3fe0a4d0b6882944119a0d810f609459b62330811062774466100e16070f3d823ec2cf60ae704239933db081de198fffbaea42f7dee19f1989e2fb5c331fd3460c73866135ad468c70cc20043f120c3105189feeb2c330d516d0ca7125b2220c2b0565824edfbc1da198b6a82f54419a2e1d06dd85eec17a20b4b046587a443dd6176b055cacf8304331e915d587f0663fa217d11e10832442d220a511e30730661012ee30c60ce37a42f4293e97c0c8797c12beeba90baf8abd4863df81984008212d103209810be7baea48a6e082ec40cc5af540320d7d0f5fbaea48a6e0c7ed00cc5af53fd21e7d065fbaea48a6e1fbecff4f1fa565d297e96bf4820041502eba9041b75fa63e0aebe8cbf4c20043d02eba90f7b71fa68a6e17b505eb833dd8ad2081105c77afa6135a5e77680090c6415b61edb75a08376b27d30de9052b85edc1b9e1fcf045787abdd752084b0617ab7a61022cde9e2b487c3b1bd3d5e90fe7baea5b4d1d5e9f2f485f3d50d1e5e9c974acba43e0a084b40f4a87a5d7521fbf041b87bdc18fe175f62b47c7a6bfee72f73e7b9d7dd20924318d0f4cea7564920a3ec0f4e7ba4753a0d8f359b828fb3dd3eba90fdf820dc3dee0c7f0baf85e3d0a520cc30fe190c655f52d4b10f6d836e4195a1f4b4be482aac681afb31484885bbb65d317b575d4858fb25d30a8d6eb4aeda5f22217b505eb833dc12be0cbf0f5f82bbc1a0a09ad0425b51a4e5ee7cf71a06bef44ebeeb8e969c47e3a7f7a2b8e98fc482b0c13864319056d85b6c3db60ddb04a582d2c3e960acb058d8316c10f60c6b0f7582dac2f360bbb066582ae55a2208d50f6a99d3c1866b3e11094879442be6085d0ba46eda610021f890425b8da415020a110b0882cdc196ef968e9b4c329c2dce60aef1b4fe4442f6a0cf704af832fc3d7ec568eeb4c23e55ad2095f56206b5a71ad20cf75620635a7f22217b505eb832fc3d7e084b42b4b15a63e0ad288c2b4fa5a4171df9698f82ae5a6135ad969dea0b6c44e329e9698b5ea05a43cfa08af065f82ffc3fa6448775d48330d3f521fbec0b4c7af42d66966904fe857f43fc6081306098284c156e090f0b57a6ea32cd3ea6906f48295c2f6e1fcf4d3482a35b4d34e5f7480669a7fc520c2ef534e11a42f6a0bd7067b85f3c3e0ae2697f14858fbc4d30a8d04d6b71a58752340d0425b4e23b8d30cc3042590c643db61f4b05558d035f7a2a550ea34f11245cda0adb0f6da81a41bb584698fe99121c1986a8695834832b5a961a869840082605d752f91104176c1a7c0d26b374fd4828fbc0d3f91167d4681a612961f4b056582f2c15560ccb442067ea6a69e177b40a86bea61096f9b0e7d4f49241472eba90f7b87c14109643197cd887b6c1b72fb310fa582aac68199ba98b5fb3f43d7530a8d4ed46aea610920bc904838341c3cf60d7b040387fec3fe25bf6e1d4c7aac63860acb0fdd88333bb5317a52323676a6100217550b5e87ffc3fa6084b0be1b0aa41bd20be90bf487fa410320c570b2b82edc3f6e1ecf04e785f3c3c5e0d2f0b9787cbc155e16af0fde859f59d520ab50f5a827a42e1e1f0506d6bbb239d53) (ReplayFast.packedGroup 6 0x81163fc7b6163f5a1e4d4c82736163d3ac7f97ac2e1214bc35b585e16c87a74171d9585854e8313bcb0b1fff05fbacc143efd85858fffac463f30b17550f5aad6e46c4199858408836dbd30b5a8f5a246a61785b2af38e4c2c7ffc2f7e163f043f82efc13ee0a7f5742686163e3aa338e0c2d6a3c2c7e087f05df830bc106e1f055742e8ce4103ab6857b42faea42ebdb6858f82b2a143dee1fbf041bbaa1411d2091d3e8c8212c14cabf88f542ceb3410968528e542d6a3c166e0dad36df6ca1618021fff0fc082104182217970f6b834dc3e6e16b7564267217d7521f1d061b6b2163e0a09ad0f26a4cc5b109b4858f8eb52178ff217550fd6984ddbeb238f4c242c2dec2ef61f174e2c762161092084b18e4b82143d92160f04fbb91241b6e1e9d6a82782162d66a705778287dcc116e087f0b4eb9125c609ef05c782830ddc892dd04c782e5c142dfe0bbf0b4eabce32e0be5054a82a44134e0beb05061b821fc14fe0bbf579cad4150a51eb05f224b7415260a0cff0b7facc16109e1e9d579c64c17b482e3058baab7815aa0a164f04f4a5415b209dd05842483724116e1eb7042b87a752a0afef8da82c20754a09d505e3fca54162f42d000f282f91258a09a5058532a14138a0beba96d20614161666091d36aa9f463b20b1fad4c82c7af42d669105055185a8c3d4609a36702821fb220baf3963fc829fb420b1fff04ff877fc3efefef90bdf778163ffe16df05ef830fdbcf1ce058baab3864135a96050bb2b98132c0ba6057302f15a42c9da6058404a0015340a340d0555913dd87519a058baab17641adeaff9440282cd4116aa8050bf7b08142ef6b404e102c21243bf60b47046385de43ef2d7990602834a41272dd510bc46d016140eeff90bc482e24e3aea541252c826c41a0eaba906bd87d1c6345a805be7b9cbdd9da18805a1f6a0e44547a09070583879ec2ef6080748a0600162eaa0a8504d6835bd214287d0f7fcc5b646081aff98baa87e94174a089f062f8345419322181332385de38ff31ebd0b5987ffdfdf209e30ff18204c18260a130bb982adc3d6e090f058785abc3fbe16bf05ff877fc3e0a084b0fd685d5593f2096906da82ad43d6a09e93a078253c2ef60b7b0fc38329c1aceb9410532afe24a7ee177ee4fcc28e42eaac56904d68253c2ecacfd10542acb65be72176eff7cc7ffd07728ef9067287b5c3eee9af9056f63be63ffea6f90b5b8343c107e9af90aff69be63ffecaf90f9b8283c1bbe1eff4d7cc5d549ceee1317f3c72be610968a790f828300410921fff587c830441a220b1104e485e5c2cae17d7069bad3e42eaac5690bb28215b69f31755051cb15a410ae09e953bc826b591f21fd50fd28235d3262c5d906ab723e7a1720d577dc4bde2361f31fff573cb7de42fee1ff7069785b7c167e09ad4d5c77de61802084948bc820c412620d310b6487edc15ee17810464aede34ef37df70fc38329c2dce8448ddbcc5d5556f209e962b4836db56f3175551bc85ad478020b170f3d8201d8ad2ed18d1bcc5d558ad209ad670c836ddf77217650f44836e53b72080706038281c2c0e1e770f3d835ec2ef608fb3e7b9cbdc148e0ae70afd8351c17ce08471a069d7dd71d2c888c8bcf79e57cf217555c8885ad5f731fe7985bdb41e37cf3df590baa779e62eee09cf06afabce35cf308010fc485d543ffe0c810540828442c220b970b6b824ddbeb21755273b85d555c3217657cb487e5b14f31755048287ad4136a1735065a85d543ffe0a390542a31e5d0f208310bcb85dddf73217f6c63cc20043f121fff064082a0418220a110b0882e5c2dae09377cb497d3c3f2de8798fffb81e42cae1fb704e7bee641a5dd079865385b9d7671e079840085af43ffe97b90fda821d418ea17d7057b8357c167e1f01053e87ebc135af4b0cbdcc26b58ad2fbb955dcaeee41aadfbb9853baeee63d22d0b9485087f5547a1abb9c5dca836535718bb9842485acc3ffe0be504eb85b7c19920973669c60ee63ffe0cad56dc87eb43fed9db98baa85d95e671adb98f8287ffdf3721fad056f6d6e6160e17070bbd823ec2dce37eb32679006bf3731fff4cdc87eb42bfd99b98fffb26e43f5a0d2ee4dcc20043f129f39675c82a0414221611059baf505b2d21fc3218c82b6c129616cb05e5bbcc39d731fff5b5c87eb4167db6b98fffb9ae43f5a1efef35cc7ffd0d721fad0bfb61ae63ffeaf390b6f8212d357308490baa87ffd9c32c569062785d954172acb90fd282e942e3e1f9f7538b44642ef60b077f708893359731fff685c879bd0972fee1058385c1c2ef608fb0b73b7dc309731fff585c9dffd875227ed1a06a22e535a20deec45cf3905c4c27e02d85cc330dddc1d0b98f48a4284681aebd0d05cc5d543ffe0a85596c879bdbe737cf743e867ce63ffe1fad069b6bce746720bbf499c87eb57f3217670473879ec2ef6167b05738329d767317553267a2e64189a0cb52fb782bd4fd35f3398bc48201dff32be30c99cc204563b2084ed19cc21242d66f7d906f282f94199209730faf826b59a731755051c8212de47208ef0642ac764131eff8904f485d943c9a8e3961d487eb4e26e177b0efd82d1c2fcec1391a06b5e65f7a217aee09cc7af416c65e4706d18311c3c061f03057d85a9c18998e398f5e8330c3f5add512dfb85e25ee420c4d7790859ec19f61e7b057d85e1c3dce0cb93821a7c63e47317553e7b9cbddc1b2098f04f487935b872340d7c7493b5bb87327ed0f71830ec14761e3b04a582d2c11960d6b0b7582e6c13760a5b044d85d54131eff890bb285d54681a4ed7789885ebc15720a85568887eb43f4a0ba55bc48587c3d3e177b4c98b44643bf60b47235985e23efb3084b78ec832b43f5a1755670caf76587b2abd905258312d8ad2d3410bc76af663fa6175562b485e3d0a521765570cab8452142340ce1ecc5d5412d209e954e46f7662eaa1ea50feaa376413d20a650bc7637670bb2ae191eee9bdfd4bb2b331578c69767e662c5d9c850bef430bb3175504da8592c7802))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xae25044082a042c220bd7059bbf894106eb5456ec287e5bfc4b0a8d7f8c85d543f2e0dad778c6b8962eaa16bd6d12879f4101e0ddf065fae894149e09e975d4b36143f7dba25f5d4ad513b44b92250bbb8357c16be8f9904c7baea43ebe1e9d6f0264897784a0a8d4bf4bf8a42f6a17c373e26f09610021f89641287a0418620a31067b87bdd3b8ac42504db87a750092c7f8e212c2994c5ee092b5412820758ff217a1470c6a09611d20b08e412fc0942f6a9344f812f8094147ea33947ccb6903c04ba18557e28f0043e2e177b6ea282decc26ef6457f7c6bf17ac8ac7f9309b82dec2ef60b071b10bb163cf8b1755051f87f4c1096ff454fa282e943f4a1ea506c78267c3c3e09e96ee282cd4136a0c4b1e00b1ec43e2e202b0bbdb4ec3bb8b0dad4ca46771618021fff5fa2a17141482083105cb87edc3fee96c504fbb17161b5aa718c2e2c7ffdbd8a0bb704e785f3c3c5e0d2f0f9785abdd752082f50e287a75c38bb5450b87687162eaac7f95aa285c3c13d2f584ef62c7af43ffee6c50b7e85cdc181e09ff4b62bf8a410fd96c58546bf613cd8b1fff7962877fc126e17f70b9fad124151a1fff5aa28313dcf0aa044f962f73142c6e1df7069f85bfd798a081d60c282a35de89bcc5ff14abce3b98b08010fc4be31418620a310bbb833dc121e084b75d4a5fa5a90a081d0f4eaf603f18bc8c577b8bf8a43d7aa98504febf613918b081d606282add7a82c18506d687a756a8a1f96e062f7d14151ae984ffa2c212d5e89bf458b2baca13be8b1f1d64c267d1614caaf44f7a2ed5151a89af458fe9a0e143ffeeba949a2b9d15fb0a09fef3a2c7ffd768a09f70bdf82efd7a89bb458fffb2d143fee1f7f5aa2a7513968b084959a287b25ad11b345daa2a35153a8993458fff85bdc2e7e0abf0b1fad515ef09bd45daa2aa8a3ba8be7856fc2675163ffee78563fcb7e152b098d458b7fb0114177db5458fffb65142c6e1e2f069f87dfc11fe16ff5ca2f9914177dd9458b5e87ffdc28a097d059b832fc17fe1eff0fdf87c7563b1e1458fffa7914139e17cf069785abd690a082ecf22c20043f128f9905088584572d1f6458fffa59151f31d6458fffa5916b6320b3ef322c7c755e71a6458fffb1fe4103ada450f8e85b7bb48b08010fc487ffdf88a1e810618828c41a9217f7324d826ddf30a09770bd2bb123f88b1fff4e2287c7415bd9c458fff87c74126e0b3f47cc8313be88b17550b5987ffdd08aa0450fb9823cc2e6e0c0f04ef827fc13d29044f422c5acc3ffe0d73055b8243c3fbedf850eff641163d3a084b76c2681177f0ac0458b1b877dc19bee584dfc2c2a758ff1df85dbc287a75ef0acb8563fc824fd8709f7858bdaa4e136f0b084f05c7b69058ff1e785ae07a6615a70aab856dc2a6e150b09db8584088363b370b93856d20abce3570b08110b2772e1610920dc9042b87a758ff1d38584088253b270b1fd70b7b826fd6b09c3858b7fb9613070b1fd35b847f6163c9a09ad6c42776163d3a) (ReplayFast.packedGroup 4 0x3b5ce832f29c4103ac7f9040887a3c143af609046f6fe963ffea9a57bd287f3c165e1f1d75d4830bbef4b1fff73d285f5d390a0d36f3d2c7ffdb74a0af70ffb87c75d75209f6edd2c7ffd174a173f055f826fdc1498ba58fffbe695c74a09e37052857fbc74b1fff6ad287bfc3bfe0b3f0fffad6942f7e1f050fffad514189e858550226d696151ade18ead2e0a94193aeba90f82aac956a8a094efcd2c7ffc117e09ff75d487c7410fda9a58f5eaa2955d4a16fd0f7e85c8c116e160f045f85ffdee4a164f0f82bf8a410feab857a226ba971d4a092f679263a97ad4a1fcf0f57b1c93ad4b0c014d528290415ee0d0f7b92b171413ee998563fc66a963ffea2a50aff82cfc2e7e1fff75d4a84142f7ef72542c268a97a94afca54152c5afdc149fca58f5eb829413fa09e305ff87c15fc520a7f4882bdc95a709d4a58beb87cdc2d6e1eb7745287c14101298a56ea2830db314b0dad75927a297414a0856d452c7ffc18220b97052b824dc2e6e0ab77052c7c155649a0a58fffbdc942fae0af70fe7824fc167e08bf0b5fa3c939e4b1f05439263c963e0aae24fb92c7c158e4a9e450b9187cdc141eba24e392c22bdc73187258fff878dc17ee1f7f0b7faac93d64bc71974926ac97864a16370efb878bc127e0d3f047f82bfdfc52b944e192c20051a4a098105db85f3c155eeba90417b7615c3898d258b5eba4941afa0cb70f0787afd0a4aeba9063f61496151a1f1d63fc8204563b21e4ef492c20043f12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xde90b2b87edc3d9e0d2f0f9785abdc149b6658fc487ffd34ca083106a485e5c2f6e17f706078243dc1499a658fc482acc3ffebfa5067285b9415ae1ed70fbb8373c3cbe095f066f82b7c3dbe09df0bef87f7ded0a0a8d6ec287a3dc8cae865218cb4193c8cb175504b482ad46c420b070f8285deceb6ea644f432c2b6c12960b1b053287c1411d2) (ReplayFast.packedGroup 0 0x7ffd6cca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b103 : f 103 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 84, 90, 108, 113, 121, 144, 169, 207, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 207 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h77, h84, h90, h108, h113, h121, h144, h169, h207, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b45 b54 b56 b60 b72 b84 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x5ec1ffd07fe81ff06ff619ec09ed05fe807b07bb70776037680ff435d815db01760e76833b43bf831dbc01d81bfa076d0db605b6c06d83ada0d6d02b602fee19fc196d04b6805b027f61e6c0e6d0336869b029b7c04d838da0c6d02360436c00d803fa1efd0fd607d6e07ac1bad05d680eb076b60dac05ad0cd6826b006b787ab03ab40d5a1aac0aad80ab03bf4195a04ac08adc01583e5a072d037e0d96c1658065a1afd06960296fc3258125a012d0716057ec0c58345a0a2d0116017ee1c2c0c2d0216820b000b61fcc07cd0de682f300f37873f033f41b9a05cc19cd8273007343d9a06cc1acdc1598059a1ccd0666027ec31f8099a08cd00660fa6f83d301d34369a0b4c034d8753035340a9a094c014dc3c981c9a064d0d260526c0498389a0c4d02260426f00260fc683e340f18371b047e05c680e343b181b1b816306634031a1e8c0e8d81a306a34391a0c8c048dfc111801fa1f7d00460f86c1e180e1a1b0d05860186e1d0c0d0d02868643024360f7c010d0f06838301837868302834041a077c1c0d83030103436fa080c0b7dc00183fea0ff503fa0dfac17e807ea1df506fa02faf867d00df43afa09f401f587bd03bd40dea1af40af5c05e839ea0cf5027a0c7ac01e83eea0f7503ba0dbaf05ba01ba875d41ae80aeb06be04ba879d41ce80ceb869d029d404ea1c740c75811d021d400ea1fb40fb5f815f01ed4376a0bb403b5876d036d40b6a19b409b5c03683d6a0eb50cbe035ac1568056a1cb5065a025af045a04be805f43e681e6b0f3e039a86cd41668066b874d039f4326a0934067d804d078d41c6a06341a35f051a011a869f414f804fb0e1a061a810d41068006b87f5071f41faa07d41bd582f5031f407aa1dd40dd5e047c05d50cea807507b560ed406d50d6a82b500b57066a026a8235401a83eab07aa03aa86d502d57f80d5075541aaa05541955821f0255402aa1e540e55c00f83f7a0fbd032a052ac04a838aa0c55022a042af002a0fca83e540f28372b05ca01ca81ef43b281b2b816506654132a01941bbd87a503a540d2a1a940a95f014a0e4a832540928112b004a0f8a83c540e28362b82c500c543a2a0d140515818506854142a02141c15e0c140415040a800507f960fe40bbd01de81f906f9705f20ef2837940bc83b7b0cf204f2836f43dc81dcbf02de0cde81b94137835cb01720e728339409c831cb823900394037a1f640f6587af01d9436ca0b641d65e0d6405650cb2879903af606641a650532809907197063202328219400c83f4b07d203d286e941748074be1da40da5035e8669026961ea40ea5035286a900a97065202528229401483e4b03920d9282c9406483a4bc1a480a4a192504920092c3c481c4a06250d120512e02241abd055e80af070960c2404250e5e0412fe00241fc507e281f106f160bc403c5065e8771012f702e20ce28271403883d8b045e076281b143588158bc3988198a04c504620062c1e880e8a1b4505a201a2e1d440d4502a28651025161e440e450322802f06917c1488048a1c4506220222c1088008a1f8507c203c2e1b84038506c287cf016161984098500c287a103a1783cf03c140e0a1b0403058741014140e7a19040905c02083c0a0e050d9e059ec06783a7a1a05069e0002fc3ff017f2053d01fc0efcc32781bf205f9049e009ee0ef81af9057c80be073e61e3c0cf9027c863e023e7803e07de41ef207780e3d80de075e41af2063c1979c12f002f21e79073c0d1ec0cf034f20a3d053c011ef870f009e438f20c780479821e001e43f720fb81bb9c177007721db906dc02dcc3370187a043d0f5c075cf0d5c055c872e419700973045c0f9c83ce40e70367382ce00ce43a720d380539864e024e41078007bfe01381e390fee838e018e61a380a39011c870e010e7041c001c87f641fb00fb30dec05ec80f641fb83bb3c1bb033b209d900ec03eec37b835b202d90e6c026ce18d808d9006c87d603d6607581b5905ac80d607567c1ab00ab2195904ac00acc3cb00cb21a5905ee012ce1c580c59022c8216001661f980f990dcc80e60366781660266403320e98069986a602a6405321c980499c113001321f19078c038cc07b836320b19018c0eeefc3a301bba05dd048c0ceec13b80c321a19050c010ce1c1801dd0f6e83b701066081806dd0d6e82b700b7787370337400321fe80fe981fa06fa417d204dc03e9c3bd00bd218dd0cf404f4c03d011ba1ee907740374f86ba02ba405d200dc04e9863a07d7411d200e81f69c36d016d203690eb400b4c3cd01eba075d0dae05aef073401ae819a414d004d30e340634811a43f501f5381ea06ea4175203a81da98757016a4335209a80d5dfc03500aba195d04ae00aec3d501d5206a90d540154e1ca80ca90254822a079760f2807290d9482ca00ca7874a034a40a5209280129878a039741c5206280a29c04503852065d0d2e0614c085014ba082900140fe4f83f201f2437920bc803c98772037240b9209c801c9c1d900d921ac905640164c04b8199204c904640064f0fa403a486d2416903a9306a402a486524129002938792039240c921a480249871203124089208480049f87e203e240f121b880b8980e2076241b1205881989c131003121e8907440344c351015121c5d062e0144f0e44064481224111001130f84078481c24361006138242078240c121a080a09808207024181204080809f022e042e81fc437e017e301f80ef8837c435e000bb80bc073c43f3a04f018f183e7023c401e21f700f71e0370079d06b8815c065c6097001710f38839c019c70d380538809c438e018e302380438801c07ec7f83ec01ec4176203b01db1836c016c4336209b001b1c3738173a1eb101ce0758c0d6005621cb106580258f0458005887cc40e60366305980198874c41a600a63864c024c402621e300631868c028c4046204300831f00180fe883f440fa037a305e801e88674413a003a387b403b443b3a06d00ad1836700b4439a20cd004d1e08d000d10fa883d401d461b50059d0cce8267006770f4e074e835440aa032a304a800a8879441ca00ca3f0d28052881a7404a038a3062802288214400a03f2383e401e4437220b9003918764036440b2219901a9de0a9c0991014e806401a460a9002910e4883240224700480f88872740e20362305880188834440a203223e0c9c091100888784038460610049d044e8684002770508010887044182008230f8e000887f840fc01e3bc37c017c203e10ef006f0c1dc00dc21ae105700170e1ce0071d007087d806c760f601b61058e018efe0b6003610eb083580158619601d1d068e8398019870d3005308098438c018c30230003087e841f400f43c3740174203a106d002d0c33401342051d0c8e00d0e1ea00ea1035086a802a8602a01ca10650812802287c1238023a0f2103900d90c16403a4205210c900490e01201e21071081880688602201e1d021082080008787f003f040f821bc00e1d82f00187407820dc005c1c3380343a09c1050e00e0c3d801d8206c10d600560fc05803982021d06600460c01801e8207410da005a0e03400d4102a086500250601401e410720819006907870703074083a081c0a41809007104188204400841c00803f020f8103c00dc0c170007021d8106c002c0f80070660413021fec018187a001a04150202801c81c19000902088100400f80c0e0036020fed03f60df6f05f601f6877b43a001a0302800c808240402001c03818006804140202000c018100037b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3919840085e242c620a310b88836441aa2175105688f7a4186e0dcf04178bfa4483134199a308594a483317890b298366c498208630fb989fa25fd30df304a588fa24fd316d30fad8242c3e9623e9862882d227bd308010bc487ffc6f622db11c388f1c441c21e310498834c416621731050b828dc3d6e17b704bb82ddc3eee08f70480831247c520a51145485cd4151a296912608218c17461f731e7088b042e36080b05ad4a5a63fba1fff06cd82e6c2f360df30bf98202c2f96092b0f0d8346c12b60adb052d8336c2c960c1b055c8297479c216bd16d488b042ee61e150fd982c0c17f12da98fb988aa26b531f890b4a8794c2f76097b04738eac27d53169504f2821c41b3a16a906ee887842cf522a98fff82fb43e1217950b928338c1a6528a98fee87ffc181a0d75069185c0c17460d9b0bcd837cc101617cb04958592c18360ab905fc8265468a121298f6d87c9a7c53169505d687bb43fae0bf706f487bcc3d4a34f106cd82e6c2f360df30bf98202c2f96092b0bb582fac3c360d1b04ad82b6c15960cab0b758586c11360a5b066d8372c3e1a3a89059a827d414a21fdd041e8794c126e0ab90b9a82a3479c216bd0bfe8ae24458216b30bb98304c3c2a1fb3042e8c9243db61f2705d38259c1bba099d051982b9c2fb609a70fde8d0842f3209e315d882ff26493083d0f298309c2d4e08e7049687ef468420a3304f18294c133a0aad06b38376c3c4d2b898fee8594c3ffe09530fb9859741ada0b0305fc87a54132a0d330f1c8338c3d3208449d44c7f742ca61fff060685ed414ea086d0bd685af410fa2009052885a34126e0c9d0b4e878cc2c660b7d058c85a543ca61ea30b428b0241bba0b5d05198239c2dce1edb041d8301c3f4e08070611826e41af12c09860087c9c5c821edb0ff0828446dc12009841e8794c185a21410f9387b6c2f8e16a7047387ef46de23ef10519858cc458217730f0a87eca7de30b5d065185b326de316530f298588c2e4616cd0b6982d742c660a329a78c7ffc4982086305d187dcc172a1655069187be44582095b06ad85d6c1be617f3050582bac143616ab0bf58246c3cb608eb0b4e82b142cba1f0d0489835b413ea168c9e38c7f742ca609f31fd88f58270e31fdd0b298252c4cc23fb186f982b0c6e0137b18b7b87e4418a23cb095d8c20f42efa0cfd05294f6c63c2a0bf896d8c31ac14d60df30bf98366c1ab621b1926089b827d631fdd0b5e835d46a820b1a9d58c20a414660df1064a825a2796308011a0085e226963080b0ff9492c62f121fdd0b2987ffc2d161e8b04c582e2c1be617f304058242c13e6094b046585f2c12560c6b0bb582fac3c36095b0fc582b2c2c560cab0b758586c2c960dcb060d8216c49823191137082af414c616630f318258c11a616f70f7f858f4167a08ff122882d2411d22ed105ca8218a63a308010bb08be027da3342106294bb4610022cd106c082e4417461f230f8687cd413192cd1840085e243ffe0a010ba885d847b221f0d0b2e8c5444c020ab9042885d9410c60a790b2a878e413320a450b148363262a3080106d087a841ada08630b2a85e243ffe0bed0628836342c521f089a28c7c2417d92451840085e242ed208490b0a8234477220a010bb0886427723080106c085b845b223d918f9182e8a5b2325910f9a830324b230d75063685eb42f5131918b6b89b82432308010bc487f742ca60b490f5485da42c2a08d11270836044dc20a6304b18234c13ae09f705178237c167e097f0b1e8354c17461f230f868218c16e608550b2a8844417fd311186ac878e2422308010fc485a543ffe16390b5285a741b1a0a51055c836bc3d322601062287a84183e0bb10bd487c2417c60d99057282174151e26a106f4859c410520cc506ce8321c1bba21e186ed8229a7dc30ddb06434bb863db636e18b6d835024dc31fdd0b2982e8c15862e209170c7dcc2da53ce18fee8594c158624609270c20043fba0819060c837e241c308010bc4885841b0217510bb0828c4614208e905a44f5862ca609f30ff9837cc10160d9b05ad8d18242c317890b708fc8461420b489330c594c12961f4b06f98242c1b361f5b1a30c93045c412461869185af270c3166b04b5837cc101609f3068d8256c1316179b12608dc842dc234a104314b6862f121fff052f82d227343175d04144a68668420b3898d0c797417b921a18fc485a542dd209e9041449a862f76087b0f6d85f6c12ce09a71650cd08414a534a184aa87e442c6138a18bc4880842ca530a18bb48234414613f21847482e442c613721840087f744b8239210b4087ddc2dee22c10b5e87dcc6b8139218b298a0842c9e0dcf04178b886698216d29b10c5aec13761edb0bed8239c194e3c219e0082f72584309e30fde4d086107a174304a187ef2504308011fe08cb0240430cd305a44ff06100217890fee87c4411221f570b6b830c42d7a09551ae0c348c3f4525c18bc487f742ca60a3d0b1e824f4698222c11560835242da52ac184008cb0651820d809160c5e242ca609490b694d3063ee608629260c5dcc2e461fa29460c5d442ec20a3104aa8218a5e83083d0f938329c3db617db0b5382d9c3f7a094305294d5062fe60a6a92a0c3624171217f118a0c29c41a8121418f4e830b42fb92e41841e87c9c194e1edb0bed85b6c2d4e09bb04fd87ef4171209431ec0822e2608317350b06481062dc208b50b064be062dc20d809bc0c5fcc173527818f6d85eea770316bd06c087c6c12160e0a9ec0c3004107a0c390541835042c420cb898c0c22a42fb9218186a1822e27d031edb0bed85b6c13760d410bf88362265030c0104dd827ec51020b890b10834e27103090b0f154a20618020bdb04dd8350417e20d889b80c366c17452701860082f6c13760d8905c482fc45a030c7106a04d4063f1216fb06fd87b6c107617bb06dd820a413e20d889300c2c141bf13a018f0a85c8c3ff132018fec83502440317050bdc4f0062d2a30010f294d0061b020b490ff98202c16953001867985bcc1465) (ReplayFast.packedGroup 6 0x2c358fe687b7a686b1fdd1c2a8300c5f2928359aea85a2c3d160b8b06f985fcc12162c150b158216c2f2222e5042a831e26bab163104288cc9273ab08cf04618fb5263ab0a3b06d38d0827dab0c01041e858643c3208cf0f9c8347445ab16fb04fd837ec69ab1edb0bed820ec11ce0ca711cc85d9c4a292f558fee8594c14fa17a30b9187c8c2da61f0d049985a326aab1fdd0b2989954158a16c506788200c3c261eb30bd1499563fba0c030b6c4a9562d160d8b06f98282c12b6086b122acfa141aa938558400836042db20bf30bf987b2a5f2b08010fee8360413e60bf30ff9837cc2fe6080b06cd87b2c16b616d91f428240c3f453e9584008ef142c621f9106c08aa5613e61ff306f98202c1b360b5b122249256107a0c3b1c8a828ec16861e4306d387ef26e2b0df3168a49c562f9a2c449d8ac33c478292b15847083602662b09f306f987c2a7a2b0ac10f444b45612960b489a8ac22a410512515964282f72722b16db05ed8c9e43db617db04b382b9c590a23989d0ac5eec3db60b46990ac20a412ba2d049e0ac784c2d892c159df282002682b085105a449056107a0d1d0bee82f74590a3fe58f2182d0c3f7937e586f187ef24fcb1ee31dc24ef9613e6360506c04cf963c7223e5840087f7416b231110b5e8c0141b0129e58fee87e0c448921e5848587c6c2d792ee5868d85c6c1be6080b06cd82d6c683122e58fee8594c158617a29a72c20042f121fdd041a830d42c6a1f9705db87a7c121e1edf06ef833a41bc2080d0b35825ac1be6080b04a582fac13160b49051885dc41752166c9d32c2a142cdd2a6586258fd644a492265840085e2419d22da506f985a2c2f160c4b0b358dd642c62160d050685a842d823cb104d482ec411112da58bc4827cc12960b491de2820042f1237590b1882d4413520d810b6082b042c1a323904444b29645b234a590e289492494b168b04c582e2c1be6080b04858abe42c96085b0b44859542f4533258518858c4614217510bc88f2c24a4b1fdd042185e0c2d79312584008346c3e360df3048585a2c1c162a258518858c42ea225d89e12c20043fba1fe9060c8263c504b0a510b18821e47f8b24c50f454bf1616a20b489be2c294419d216309de2c5a2c17160df304858256c10b624449ae2c3004107a16190f0c834e2638b0df304a5487161a36171b0f8d837cc1016090b0b4582d2c1c1620e09e62c5a142d292cc585168277a698b34b105ad493162fe6162a9c62c37cc2d1616309862c96e4129520c5841e8794c3e260c9313a2c28cc3f7a0ae719a2c5f6c134d23458f2985b6c17b61edb0bed8279c15ce2b7898a2c5a1c7b0a0a9306124b9163cba0ddc9b22c2aec130e0825061282a4c1c112245862185af2788b17db13c24b11614a2287905c6491167d0a08629c22c5f6c15cd28458473828ca608b3ee10f5d481162e3a0d1d05874be1615ce0a3313c2c329c7df13b858f89828ca570b092b04ad8e8042da53d85845d85a1c1c12082492c2c3004107a1619068c85d12430b1f3506c04fa162ca6177311704da163db616fa9342c376410093a85863a83602550b0d990f3c4ca1617120d890fd88d412590b1e5305298314c2e6628858639828ca610b08590fde4821614760da69f82c256c14f20df3051549c163f12087b06bd8b964105123058bea85c5414652d058bce828ca6a0b09f10414494164b7208629c82c7b6c2f8d29058bc4823a42ed20b489f02c5d7417b92e059b10836226c0b08010fee8594c12560d1b0b5e8f3843d8638b90bfc490163fba165305618368a600b0a99049c4801663b21fbc9ffcc28b42f3d2ff98fc482f6c64f217db0bae821ec47323df986ce820a25bf3315904314d7e6197231d90fa187ef253f30d430fde4c7e617ba0d5d04144fbe616ba0bdc977cc29e41b4626f99bc0858aa75f30ca106c04abe62f12094b04958346c16923ce10b0a8dce271f3169504438321c3db60ddb0bdd8239c188e21a1145c4ade615660a3299bcc2d242c2a0d549ebcc202c2f3608629abcc5e242f36085b04058242c2c960b8b173cc7a2414521630933cc200478e20d80953cc3614144932798b6d82f6c3db617db0f9382b9c78413879855c8980250f31631183cc5bac2fe61e8a9fdcc5eec10f61edb0bed8589c144e355899dcc242c10b523b985e68f6e62c1a2db990ac8218a6b730af50576496e61be60d9a9cdcc20043d8216c10f448cd642c612eb9865087fe26d7309db06ed832ea757308010fee879d4134216bd0b448346c49730df306254e2e615420bf8945ccf0042fa930b986f9827ca41730d8106b882d225e730df304ad4dce6135217f8939cc36042ee21eb105a44cce62f121f6905b482d225a7308010fb087b841b013939841e82bf447b1313984008358419c20d80971cc33a43f9a0de10b448583464731e4b0505835aa78731f3f05eb82ffc3c5e0adf04ff82fdc2f7e2ad904774bf6619d21fcd06f08218c2d1233d997ac85e6a47b31efd05594f7661a7208050b3c87ae24bb3179106c04e7662cb20a590bf24c766107a0cb90541834e25db31fcd06f08dd6446b2160c956cc7f3445b132d99ec0834e245b326611eb08838469b3168b05c5837cc1216095b042d886c27eb30df3068d4bd661016164a9bacc33a41bc21fcd05184ad6619460d7299accf5642c95235984b58f5661016098a96acc37cc15553559849682ab24ab317db043d820a252b317db04dd4c566141a21598bcd8202c12d52e598bae825a26cb3278104144996616ba0a329d2cc7e242d2a1e53043d8291c194e0ae711cc820a417ba1e690fae85f5419660a329bccc5f6c148e17d49dccc25cc14652b998bed8329a67331f5d051948e66194e0ae71e0085f726b33083d04d382d9c3f7a319984298220c14a53e9986028301c3db60906934cc3314110e0a870f6d85f6c2ff62c9987038d26613721e78924cc5f6c13f53899840085e241b020b490b5085da41461371984008368413420ac4958cc594c148a1e3306c64f466100217890f88822441061)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f209aa1cf03410c525438b0e881742ffe2283172187f3c72392e4395218a8742fb60ca71f024a90e18021f890b4a8794c105225750bdd87eec14f61edb06ed828ec2d761f27068387b9c1b120b890bee82f7414e2099d06a08f0e418c208611341828cc112a167313c649a0e107a1e5306e185f0c14092283860087e242d2a083d0f298a7742d62167105388b1f43fca0b55186e820a42f761fbb043d829ec3db60ddb0bed828ec2d7616fb04a38589c3e4e09e7068387f1c17b60a2704d387b9c1b1209711e1c822541a2a35c506a082c842fe20c61043082984125a39fd06ee8267414660dc305e187b3273fb083d0f2985b744282174d050285f0c14661633050f85a7c18fe0d25113e87ef4176a17fd055687d8c2c7232d9058c8cdf410aa3e851ce68251266fb1fdd0b298c9f42da60a131b3e85af4163617f30f6585aac5cfb16d906e24d9f62e6a08631edc85b847819327d92828256a44fb17e31c9c8fee258fb0c010fc485a54107a273d041485eec3f76087b063d829ec3db60ddb0bed820ec147616bb04238341c17b608070f73836242faa3c39115e8786412320c050fa682012457b0c010b4a820f43ca60d4113c68318410c20dc3040287ae41bca2b4c939ecb4f478713b3d86008362412d216bb0f688bb825a7b092f150e85f6c160e16c704138329c15ce08171e2e898f618021f89041e8794c2eba0ddd0f4e826746bba088d0519827c43de20c6906f885a8c1a821ecd06b98276c3d060b9306ed8799a6bbb0d8904dd85f6c7a9929dd8fc482e242d7609bb0f6d85f6c2f760907056385f1c2cce08e70bf38291c194e082913ae8c3763f1216950f348fc343e2a0b6e93aec5a543ca617d5182e832cc3d3a16dd1e2e828cc111a3c3918aec20f41ba23d4d0b518d6a43d9a090504f8835cc1b060b929e2ec20f43ca60dc30be182dbc1ba20e04982ec5d741bb9205d86ce821c4171216bb0f5d826ec3db60ddb0bed8309c2cf60d470f138299c194e17dd1d4e820f43ca60d630bb187ab2753b329d1722824b2653b0c01041e87ab42d5a1efd104e85aa414421f8d05da482762d2a1e530f9985b943fc5271d8b2982c8c5c412b1d855285a52663b1f590b5e48c7611720b99168ec31841a81351d84f582fac7959391d9d2c85f6c13f635c4908ec20843ca13e1d841e8b0743ca5361d8fc48259c483a3658950ec300417b609bb1d464f07618a21630960ec358c16c60852920ec7e2416ce1f670bed828ec194e0bbb05ee859a41b113bed9a10832e257db1f890b4a8279443da0b7905038376c3d7608a718f6cc604171121ed8fc485ca419520b890bee8ae6413752aed8b5285a5265db0ba312dc8f6d279db1fc30fde4b3b617b609fb045c832e417b2314c9876c256c16b60df30405859ac3fe62d3905064adb62d460e0499b6c5a543ca60d150f898e8b26adb0c1d0587495b619e20dc49cb6c30743dbd296d965687f5a62db1edb0b7d8d7127cdb16b9063c4b9b6196a1e9d0626499b63e4e17dc9d36c79941aa92a6d85ae85a8c1599226d8b4a82f945a592c6d85f2820a268db165304958256c2da617230f0a85fe27f5b1789199c83554102a161504c282d2413620a449ed6c5e643f792dad8bee82f74133a26589cd6c20042f1209310598829127d5b0c01065c822e4184232009d56cae142ca52aad8bc48594c2f4a09849e56c78b412d92cad840085e2412620d3106444a2b617ba17dd06ae8c8527e5b08010bc4824c4166208449d96c2f74425217ba9996c794c11ce17e719a64b4b62f3a0ab29a96c37cc14561fb89c96c5e2412960aab111a82d227c5b16950f298291c15ce3a2d91a685f52545b0a33064a85f52445b2dcd0b294f0b62f76087b063d87b6c2fb6083b0b7d8301c134e080704dc897324f9b165314e687d9410c60d9b06f98b7361256095b18c649736769a083c9ce6cce3412b529cd843189be43f7121cd8b4a820f42faa38f904238291c3db617db0b8385a9c13f60d3918ec832e41bb21fbd05c287df43e892f4d841e827ec134e35f89da6c36644be92b4d8b51828ca669b0d73051948d361bca0a329ea6c37444e092d4d8600828443fc20d409ca6c2b9c529b2d0511cc4c53617320d4090a6c2aa42fa93e4d8bd8835025c9b087105c44d93618021e530ff68e1d41a8217b105c48c9d42d7636210bce87b6c12ba28449026c27443cc13f8d8f72828ca5f1b0a7105c44de361a2a0c4e93c6c300418c2086104824ce361be608aa91c6c594c1a961f4b0bf98242c1a561f5b18c6c5b4c2e463db09f46c941412952e8d8b29835546b6a0bf89d46c3624551b0b890f788c502451b0c0106c482e243de22d009246c79a47e19388d8b4a8799415ca310d04c74fc363f1216950f29829a4192a0d890b5d826ec3db617db04738329c721b0a3304ce83772621b178906cd82e6c1be617f304a5858ac1692085111004883612d6160c9e06c20041b36179b042d837cc1016090b04f98252c12d60b8b19fa49fd63d3209449dfac941413e52bf58b3a8283267eb0d8118e88a414141a16a10518497d663b20cb904bc85df43f7921f5841e824341906170c9b7ac5e2412963db5157ac2344169132f5860087e244aea0d4105cc89dd4105217bb0f6d85aec180e0b890410835e24eeb169504f2859442f62177905c48281c1bb61eba92bac7e242db60bdb0f6d85f6c2d761f27043d82e246a2a17dc953ac5bf41845327585c48a56447313c758b4a85a14195d34758503891d61bb61efa9c3ac7e243ca60bdb193c85f6c12ba087b057388e645a0a082899dac200413c22b149edac5f2c125638789adac5c8c11ca16d29cdac200416c20ae106c0486d64e2a0b8d14828dad6638a0aea935ac5aec13760bbb0f6d85f6c147616a704738329c3ece2414945ac20042f1209f304a58bcd65f8a0d809b9ac949445b12735951282002766b0a51063c4acd6168e1f47046387b6c2fb6083b0b538239c194e1767120a484d612560aab0b2d82fe42d8a0ac50b91833c43c25223585b8830541589) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17070b438a9e271b70b891bad8362261b731d10b184836e3de6092e9fadc8a343f6208289badc7e245e3628809dadc300477da3421118e48d6e5a3a08b89eadcf8742ffd2d5b8b4a8366415ca1f449cadc28cc62da08e698adc5f6c148e0ae711824b96e773617be9b2dc5e74145a23989d2dc27c417e22b1a992dc2b941b3217449e2dc31641a812c5b8f29821ec148e0ae7051987e242d2a09f10b8a820a43e5217d49dcdc7bd475c52b9b9a10822e2673716950f298291c194e0ae70bea8ee641bb9299b8f6d85a9c6841219b85c48dc6c1b112e9b8f788da6e10e20828934dc20f42d760bbb0f6d828ec2d4e1f6715254d26e107a16db061d87b6c1476096706d38a92a5e3709f113f54dc6e18021f890bf88bfaa563727eb06a04cc6e145a1f89135a89b2a5a37083d0b6d830ec3db60a3b04b38369c7fca0c52970dc2d9c6c961e4306294e86e18021f89047382b9c3dce1edb0bed828ec2d760bdb053d82e241b122feb86a0837c44fd717b104144efae180209670bb387d9c3db6083b051d85b6c2d4e0dfb05dd8350477da162105c44dbae10020815175c82b1255d73ceb0fc44cbae3ea2175104514f3ae2db60bdb0f6d85f6c2d76087b05c48362410e20df104144ddae3f221e8c93b5c20042f121fff0498834c4166217310f24828dc12ee0b77047b87bdc120217010624859247fe60c77060e8d1ac78d716950b5282fda68d7169514358e1ae3de60bf69435c7f746f161fa306cd85e6c1be6080b055582fac3c360d1b0b2585af42ffa32cb1c5587f5c4d5616770f3682174145a2d8a9355caaac19d2296c9555c20f4164a172505fb832dc3e6e0a9313a54e2ae145a362b1405830043fba165304b6879b42f6a1703042e85ecc17ba362105e28329c17120cb70bed87d1c51021e2104864d8ae3ffe0bf7124a8acd46856165d1e25879b42ced342b9415825b47b9616769415c5ed412ea167706008acd44d6a090d06c482e243c4217f106a04f72e17ee2b35135a8872c1b12176d046182c3243971f891b2589ad42fb626cb85c488e6411523a589965c7f7410260d031c65828b45296280a9c65c20f43fae0ce914b685c9417ee1f3713a5c230c18a609670bb387b6c107616a706fd87ef410b23bec94a5c59b417ee085d1b258ae6417b9364b841e8269c16ce2a4b8fde8314c3efa08529e25c20f416ea1e5d048682c3417ba08fd0f938fe2e3f7a2f8b8f6d85a9a6f171fdd0b118d82c7b160a03197148e2e3eea0d409ec5c862c10c52d8b85ee8329c19d217db14b68afcc17ed218b8b4a87f742ca61e5306cd85e6c1be6080b055582fac1a36095b0b2585af479c22c130f118380c12060b3705e285b4c12da0cb70516858cc2cee0d150f2e82f743e4e1edb04738ccb43d260a329b05c7f7410c60d9b06f982fac1a3616bd07018280c12da0a2d1405c59dc3cba28929005c29841a813ff38b4a87f7417ee1ef310f98cb8a57e70b25065b88fce107a09fb04d382d9c4c2639f39a1087ef419260c5290f9c5a542ffa16a50fee8594c778a086306cd82e6c2f360df30bf98202c19160aab0bb582fac3c360c9b0b2d8256c15b60acb065585bac2c360a5b066d8592c12d63eb304918348c3c460e0304818280c166e16d10b698b7e43fea096d0b3b85fb43cba0de10feb8a24c576609c5065b88a4c169a2b1295d9c2954132a1795061882f14151a0cb7069982a4c6a661f6304294face2ca636130b8e8e64c5bf21ff51119859dc2cda241304b68ec4c10ba16d30409832dc68a61f3705b28d4cc10a61f6304f1834cc193a2c0906ee4d4ce3f12096705b387d9c3db617db051d85eec194e0bbb06ee836241b3a35049119c2eb43c9a16530fff87c3414ba0be116a98f34c3d2a0d951ae98204c136634530b6987cdc56322c5304224d74e2ca61f031409832dc15b20a150b6885b4c18620a8d0528834cc3d323f2d06714f34e49a628131a69c7b14196d24d38fee8594c3ffe081305818d14c158a1f3706898254c2d3a08e306c68b14c2c892d538b2987ffc14aa09950bca8fe4c102634530f9b834941a2609530b4e8238c1b1a1e451629c29443d31345385f1859c410a60b890fb3828ec17753f938b2987c0c50261fb3065b85b4c1a4a0ad9067185b441a660a8d06184e64e3fba17b50b818340c14ea16770f2e88a4c196e2a9385e28265413892293854987fc415da0d8906938e24e3db616ba9449cecb43f121e5d170285fc41be2364d04144ec4e2c26096c9589c5a541a2a0dd9194085f6c3ff60b070523820142faa1eb904f28d4047bb13613910987f5a4c27083d1df68d08413fa0a529109c378419d208889609c26541b2a296c9209c29d41826096c9409c20f43e06096d04ac859dc15261ff106c485aec17761edb051d85c1c2d0e16a70fb3858943f7a085306f1836125dc71e330b464db8e14a20a789371c35341ae53ae38b6f82f5c59c532e38b5e894141a353ce38b0e8585a59c708bf18714d38e10c60b9b0bf985bac131930e38fee8594c79460ac31bb1c2e8c1b36179b042d837cc1016090b04f98252c12d60b8b04008c7442c1a29051e0685b042c61266386608360274c709f30ff9837cc10160d9b05ad8fe8a68c7166b04b5837cc1016095b0bcd8fe8e7d0a1fa297d1c5c841b0137a38bc487ffc1a52169c95d1c30042d2a083d05c485aec3d7609bb0f6d8376c2fb616db0b53858ec1b0e0a4706a087ef42faa39d906904f28e55b225431c918930c14aa3f231de185b846a853f238b4a87a3c164a17250497837fc2ffe3c390bd785a7c143e0d1514e14e48e2f12165504aa8fa143d1e095b05ad87d6c61da0de106f98202c121637430b458312c3fe61f4b173c8e262404708010b068fb0c2d8238c5068d4ef0e6a8617910b1885a2c13160df304058346c12d63ec294e1c5a5415ca0d9910e64fb0e10021fdd0b0682834408216c10b5e858c41c060b8b19dc87e8a49871e8f0674837846e8635429061c20045db20ca1171c4dd0e7372160d0b35825ac1be6080b16d28b50e1316) (ReplayFast.packedGroup 6 0x1e4d17134a93e3f1216950f2988e9c682e2aeb198785aec3d7609bb06dd87b6c1bb617db041d85eec12f608fb069385f9c16760d8705238329c74b20dfb0414837c41aba3f0d06ee85f5412d21e9d04ce828cc711e0ae51efb88c3a711f17e50b3887d343da20b4d04a8835cc11da169306968ae8a661f2541060048c3e107a35dd1d9e87d343da2332d0b4987ef4147239d9069c4b83e1be6351c9b07c7c8411420dc49d07c5ed412d92a0f85168e9642fb60bdb04dd87d1c17120d891407c30043f120a71150e8350410520a610bdd824343db608ad13364f7de3d2622da96fbc294474f535f78fc485d24185220f694fbc20f42efa16fd065c4fbde57ea0d80977bc20043fba0819050c87e3c189e0ac510c38211259ef1f770f9b8e6b4739a22c0947bc5f6c663530f78f71828ca41ef1f890b4a8794c68ee1f29055482f94171216bb04dd836ec17761edb0bed820ec147616a704738329c1bf61f6705198b1dc3ffe20fb057f4f1de11fa0a52963bc2d741bb9347797e38ae9c656e396714db821c41b3a0b89193a85aec3d761edb06ed8309c2cf60d470f138299c125a329c94dbc28b42d2a333b1b5b85f525d6f26b704734dade556e2e4c935bc28b43db6266c955bc28b4717532b7860085a543ffe0bad11d38d05c7eae17f10ff88b0dc2faa2337047f8297c5b8e08850be68b4da466f20371feb4f4de14e60a32969bc7ffc2f620b890b5d87b6c170e2237054a85acc7fae1ef506f68206c7af60c1a911bc5a54112a2ad6961bc291c6cce17db0bd8826ec1711303785288975a406f0a2d1b264ff5e2d2a1e53156b87b4c112a3e670bd882e24137617db149d8e75a4baf3bc506184e75e3ffe177f047f82d5c16ee1ecf052f87f7c7b2e16be956bcbd9c2f620b890f5d836ec1bb6083b0b3d8789c1bce0dfb1acb4fd5e2d2a1e5306c485aec3d7609bb06dd87b6c1bb617db041d8349c2cf61e2706f38291c194e0dfb046385f5458ae3c570f2987b4c52753c579e63828ca58af1fff0bbf823fc16ae0b770f678297c3fbe26970b5f821c42d2a1fff1acb822547b2f096f05828ab626b2f0c01041e8794c14662f670fce85aa452ce0c21100249a5e3dea2117114b8f99c5ecd22978f2987ffc168217b105ba82bb412e609b50519837b4121a1f9d040d8306c139a16a906f98202c1b22094b04c582214516a31179482830c2422f1e530539828cc402e17b1041e87e7452ce09b50fde823d47ecd341784738e86c3db617f1180bc5aec1b1120178600820f44dce0d890b5d87aec3db60ddb0b6d878ec170e1e2706a0821c43f3a29670fde8264c13062547054a49b9e180217f10ff8835042db609db0f6d8376c2df617870f3382a5442ce0d929fb3c220c1a192f678f298ee9c1b1216bb04dd87b6c2fb608e70653828cc798e39678fff82bfa52cf39390bf1836b242cf17d910c04f99e3ca60a7315334d99e180208471f408291a54cf0c010b4a8794c774e0d890b5d826ec3db617db0b6d8349c148e0d410bea825cc6b713ba79ee383002574f27c719938fa9a474f16a704d38369c3db617db051d85aec10f60c3b10cd4fa9e414e26c715538e29c578e35c69553c20f4694e258705718ba1c10a534a799fd89a6c5c9938a78fb3828ec17762e4c9053c5a546bb617d5043882e242d762f8b1b7d4cc9e3f1208a9157d4f49e12061fb29693c37041a160b0b06f985fcc12961e8b1aa34f89e7f1616ba9713caa5463a232269313c30041a823beb1e034c89e10020d811de287e447d2a08310bb48a4142da20d4b1fe3c5fcc15152fc798038a5ea6f8f3b5b06c449f1e2f622afa9de3c7b8c19892bc78b7189b1a678f0a2d06df48f1e145a0c769ee3c5fc45b8f2aeb06a04d71e6332083c92e3c2c7c1a4a0dee94e3c5b6c18761edb051d85bec12ce28069363c794c1466087104738e24c17113cc78bce8b912598f1e530fd882e242d761ebb0f6d8376c2e0e08e7064382e1414661ee304624cd1e18020d411b5c834225a8f21e507054d51e520a163092a3c5bd4409939478b4a8250c688e083b06dd8591c2ece0b8906c485f5418a616b10be28811c189d3447860087f6c1bf60d41061c822e2408f0dbb0bb382e2418a60a530fd88204c3ec61f8f1549834947d0e0aaa92c3c7ef42d4e1edb0b5d8b932430f2d5904554fa1e671a16449743ccfec57620ab311a28279c1bce0be70f6d8376c2fb617bb0b3387aec71b63bfb05c44fc1e3f1216950f2987b4c64760a73063985f54148e1e470bed828ec13760aa705c4822a41bb93e0784fd8269c4ff536078bea8981e108e0a470f6d85f6c2d4e37fa9e03c5b6c18761edb051d85bec500f0da7107d4c01e10e22afa9003c5e2413160b4b189d4dfee13f627fb85b3883ea77f70d891b8d85e4a67f70c0104b387d9c3db60a3b0b6d8599c17760d4106c485fc417e217929b7dc2eec46f60a3b0fb34abee171232fb8b5d836ec17761edb041d828ec2d4e0dfb0fb3883ee107a342113098314c117209830fde4adee15c60b43052948dee72f61e529ebdc37cc1016095b0bcd89b8272f70a731f684a5ee2d2a087105c4826ec2fb60a47193d85f5274f70863137c831e264f71e2f143d489ee107a1e530f5182de43cf208b3153a4a1ee3ffe0bf7056f82ffc15fe1f3f1c5d82734110a22ba99ddc7e24107a1ea30bce832a453762a750f3c4a6ee3f1216950f2985e7419520a3305bc8225413712abb851687afa65771f4314fc48aee145a2e5a9e5dc794c194e0ae719cc83772717720bb0f294a2ee171230450462482ee2d7609bb1b1087b6c2fb6097304738a53266771f8905238791c2fb60a3b04dd82a9c63d9293b86ce8ce6a62770b4914828334418612e3b85288bbe26c7716950f298291c15ce2a2c991dc7e246c96269b0bed82e241152339a9c1dc300418c20d08981dc7e242eba0a2d05ee87c9c194e1edb0bed85f1c13760acd0634836226bb70c010fc48211c148e1edb0bed85b6c2f7609bb136dc2e241b122adb85388ba6c1a8122db86c485aec3db6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e7057387b6c2fb60b4717a6828b49643083d138f87d0c1bfa170ca190c5f6c74b27fc12fc05b48612c27520a690cd084944175219de28f462aa430c1d0b2b594861ad225d6a290d24842c2d79218fb28e9eab24316950f528c3ba924335f715075c48617ba0b5d0bae90486bf020828bf10c797417ba1f27065387b6c2fb608e705b39e88618a6522105295a88614a20d8ca510c314c98420a52a910c20f43ca6171304498e6bab8430bdb16a68f81a9843083d0f298278c2dc644218fde82c4c14655821841e8269c16ce0c5305298224c584140218b71828caff832b351e228e9badf83089504f285f52ef8309670bb387b6c107616a706fd91702d783178904a58232c16920b710bd450f062d2a1e53130385f5417ca0a3304739d20415cd45c19a109c70477da69c19d57822e2938361c1048f5c70612ce299b26605870610021fdd041a830d4146a1f97044085cf4f582088531605eb062d2a0d25059287bbc121e16e5166358b06fa820b8313038a71c8e824cc1860085a54107a1e5304b385d9c3db6083b05c385a9c11ce0dfb0519822e419720be50bea82a54ae830bd90bec8f2ba8e831e53052985b8c146608e7057387b6c2fb616fb38405f506145a1edf334095904ca8235f70487595062f12165306f0830342cd6346306f987acc2e46094b0b6582aac169216d905b883712ac8317890b2982f84181a166b0f35825ac16d6346306f985fcc1016090b0f598252c15560dab04c587eac17960b491482828c41aaa093904d4833942f0a6d00afc0ce5343ca56f818fc287a129f031f890f29820a414f60a3b0f73828cc2dc6099d05565ce06cb021694a9c0c259c3ece1edb051d85b6c2f760bbb10cd5d606187620850fde59606a2021f151f165e6063c72331d0400878e4600a346ea8c0c794c10f60a7b0bed828ec6b321ee7187b5da062fb65100ab40de2041711668185288d38a8d033c01047382b9c3dce1edb0bed828ec2d760a7b3e40d620417115c8184149b2062f76087b3a40c7b6c2fb616fb04b39c202f1033f5b0fc4562063f122a1d1b4d5220613f6708184d3883eaa10316530f59836cc1ad97f01840087f7410320c1911165dc0665f6740106c459c0610021631061885c842da16b01840085e241b2a091505a487c4411220c30ae80c33a43e116d01850a87b129a0317db05ed8b532aa030d150412594063ca60ca70573828cc133a2e44a480c26ec3e8e21eea880c7e243ca6087b065382b9c10522d0506ee5d8062f3a0828ab00c26743d5966018fc489c042fb6087b1942820f42d760bbb0f6d828ec2d4e1f671cf95b0063fba780104225d0063f1209f112ac88fca880308852c005e00612fa0a44ac00c5a5479fe1fd7160f8e1ac677e1fdd13b58cb8c6bfe1695054282cdc1a460ce90fd18cf64595935ff8b4a85e543e4a1725054285a14166e0937069187e8c173617f305658e3fa45ff0a2d18774f3fe2d2a386b19df8a3fc17ed38ff84cc8b8ea51ff3bbf0b4a87f744efe165519bf89daa4eff16950fee8e5fc66ff0a85059b8bb942d7a3ce10bfe8f1fa72ff276b197d85dcc3ee608551f4282e2412b6167106f98b3dc18b608e29e3fc2e8c1b3627ef06f98204c15560beb064d8e64c3e062813056c832da777f0c7705168a07a677f087d0be68d57c787e3e3f11e3886fc3fae31bf86f08c87a437f0b090b9a82fdc3f12169504318366c17360df30bf985dac2dd61e4d0f868d38c2d1a0a51064e824dc2d0a2c091afb837742eba08290bdd821ec3db617db0b5d85bec17b609a71be34f8fe12c208630bcd8202c2c96096b1a0f8a77c3fad3c3f8bb987dcc172a08550b2a8fa1417ee296f04ad8356c2eb60b0906f985fcc1416166b057585aac11d621df04b08a77e12223041063b4877e76be2adf0bed8d6643ec60be3167b4ab7e3f121695043d8329c3c9a1f0d04c685a3414a20c9d049b837742d0a175d1afb820a276bf1fdd0f3e8b3dc68a6301f04098d34a6abf083d170f8ebbc2fb60bdb04dd827ec134e0b67138f87ef418ee379f05ca859547d0a0bf706ad8d08418a617f304098324c2d5634d29bcfc5a542e6a3db904318366c1736179b06f985fcc1016176b0b75825ac3fea371f0b4283784126e1fd7052882e241b120b8d1a71832743e1a17dd0fda87c9c2cee1edb0bdd8dc6a6e3f20fb05fb49c7e1802083d05ed827ec3e8e09a70fde887d41a860b0d067a8360c1a8209210f9c4b87e12c2321f130fcb53417b617db1d774c87e3fae341f1c0f8b07e2caa296e9a0fc222414aa0a889c0fcf5e42c95281f84888c3ba603f083d0b388d14c17120c931f1349fbe69360c010fc48d92c4d3617db06c482e2410f62ada9cf7c20a43de20d4098f7c33d41a8121ef973782e241b120871140749bbe475e0a529d77c7e243ca6087b065382b9c47320bdd04ce8367464dd28ef97378c3be3f1226b5159a8e9bc17120d890bed821ec194e239905ee8b5be115216690414495be3f7a0db506a04a5be12aa3e8504ad892e452d92e6f8600820442c220d409d37c269c16ce206e9937cce641051226f91d782c3278df1fbd06da88e2a68df175906c0491be11320c991437c360411b216bc9037c20f4475e2e1b1bd7c294c161a170d0f4187bf43f7923af9ff2820f27b5f083d0f298324c3e2639af8fde82b8c146531af8bc485e7c18ee165705a44dabe19d231390b444eabe1802083d041c87f64795f3c5b0fde4b2be107a1f99042c8e2be688e1fbc9457ca83c2f9a20af85fb82b7c17fe09ff0f1782f5c3e7e17bf1527830043f12169513a78e73c105217bb0fdd821ec18f60a7b0f6d8376c2fb6083b051d85aec2df60847065d8341c17b608070f7382e241b1217d505388a2041a82383b04308d73c457a3c389ae7c2c147bb208ee9ce7ca8742fb60b070b638209c194e0ae7040b822143ca63c390bae898f41bba0a710f4e826741712088d051985aec3db6166718ae49d3e3f12248d060087e24105217bb043d87b6c2fb616bb05ed82e2414e20d4105908221445b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a905d485a2413da3aef06b685f6c10262e1ab444c5a542d66770905c188ebccd0209a70f9785f6c190a43f0bb84c5e243f124e0905a487aa4122a53090bed821ec8241530984d38b86cfc42081306ef85dc418ba0d6d05f587fac1be6090b0bc58312c175609ab0f8483554afe20bb10fc287b14123d4e098bc4831442c621e8b06c585fcc141616eb043587a34193a0d2911cc835542fb60a152bf88247ae813165324f885a2c17160df304858256c9013085b3804c5b4ca01317230bd1580262ca609530b4685e8c126608a304fc83552afe3083d04d382d9c5c360a5306498b08297e30bdb193c85f6c16ba43f1afc08e962fbe3168d049983552dbe30de926f8c925451dd75f184dd91442abe308010bc4828c42c621f9106288bcd293e31789185088fa42c6161f1982e820a283e31fff0b2787a7ce2620a5ea778c20043fba42f1041a87a7c2c1a166b06f98256c7d0a08851edc58bc65dc61652a178c20043fba1fff2a9885fa43fd20819060c82864162e0c370b1b8593c3c9e0b4f056787b3c179e0c2f0f9e92dc41a0a47b10b4a85a14150a098f13e682e3a96e3169504429d4c43c5e1ef323d89c6c414aa3c2533d882c942e4a0c4f0fc78366415ca567106ec9c1c4434217bb043d87b6c2fb616fb04d38a682ace352710bed87fec1c0e09b90f3c83644e4e33bc50b18549c61802083d05ed827ec134e3bed1a1082ce43fb2083906a087ef4178217c106f189a62e0e3169506ec834542faa0847052387b6c2fb616a704fd8a682cf6361b10b4a51ec62f12177304aa8fa1412b60d5b0fad837cc2fe6090b0b458366c13361f4b0b18828c418a20b4905d183344614208a2b8d8c5a54fd6261b18ffb837a4bdc17eb186748f094d5620b8f0bc48218c778a0d9b1abc8c2846e296ab18b4a8287499a221a13b9885f6c148e0ae7040b942c416ba08950b51835ccdf42336d06678bf6419e20c4ea858c5a547c5a378d39c087974199e0cf117ec5dcc6134e0b671a108294cb0420c5304f185b8c199e081310628313c19e216891549934c65ab20c4aba98cabb43c5d55318fff9c4c416ee0a5f2bf0564c661720d9ab498c21547e0a3e84b898c5e242d2a165332c8826941b4a0ba50fd282e5c2d6e09b704a78267c18be095f0faf87d4c110a48310b4282cbc14a22df7063c825541456162b06f985fcc13e61e8b186d520c62d2a1fdd3d68830f42e6a65d10b07837a4154a579104009d6442c1a09550b35825ac1be6080b04f987a6c1316179b0b18828c417461f91197583602cba3080106f0833a4eb22160d0b2a859ac12d60d6b1061837cc10160a0b04f98262c3c960d811e8a858c2f5a316952fc88378419d270d10492859548aa20adf05ea9b34643424cd18bdd821ec14f61edb0bed828ec12ce09a70f7396582e1a3080125a8859ac12d60d6b06f98202c141609f304c58792c6eb216310b4487e4475f14b518fee85834141a6d6138b087cd4757209f32ec88fac41be60e031b80515462d2a2df705979a144164a1725056f8587c15de1ef30572836645b720a0d1011976442f6a085f0bf68797415260be304298259c1ace0b670f6d8376c2fb60d2706438329c3eda0cc50b9683772d0a30d5505d587eac1be6080b04f9825ace2c15f918b4a8583c1bd20aa529c855e4612c231d104f9837cc1b36086305b99538415bd53918b4a9f6443de60adebec8d7b8415bd5d918fee829d45a8e6960bac8c5cd447715591923a8321acb2308010bc495f843c620931069882cc42e620a17051b87adc2f6e0977047b87bdc12025a9105849ea46110a31bead48c5a543fae0de9055293d845a9a0bdb0bed82b9c78024ee105fb5d246780208e7057387b9c3db617db051d85aec14f64510a848cc96c2d2960918b4a8794c133a227b051982d542ce60e04ab88c7d0411820944a388c2114d8021e98ad88c3004ae82083ca588c20f43d460d9904bc8308caa220cfd0f7d8fb845ab5751185ec83502aa231ea314fb8308a8a23161d3e405e446107a09a705b38d084b2c20c5305298339c2dce09e306ed820ec3f7a1fc70f6387a0c1546088d06665a8463db617db0b538239c16ce5960a108c7e242d2a1e530432831942fa974118bed8381aa8231689340887a2288230c01136d87e22b0230dd92a805a0461002178904d8836c44171601184d38d084b0417fe194e39b204a3c16fe1840085e2411e22738abf0c2004110a2a9518e89f7845b7252e10b06828343e6a16a106c05f78612aa3e8504ad87d6c1be6090b0b45859ac3e9616310506831443f223898a8f0c30043f122d4d2eb09aa82bdc342e13770cb5349dc316db05ed830ec3db617db051d8259c15ce0da72cb05cb86552a31d0a970dbd84c5c33e8d148250b8618021f890b8e97584a9c21f3105c455386180279610fc45138612aa3e8504ad82d6c1be6080b0b4587fcc63a20a30bfb0c259c1b4e5fa0b7b0cef1414614f618b0e91002eec32a95169c94d82cec3166b04b58d18c1be6080b04ad85e6c4e395361840085834141a08b51d42575862e3a32fab6b0c20043fba160d050685cd43e6a4e60bcb0c5c748d415961850e93482d2c30801169c8fbdae2c30801169c85834141a17350f9a8eae41b014e61863a9c982ecc335f71457559866bee6c81197d820a41b121ef117c68989ae4c308751dc05498679760828b130c20042f121fff058887c4411220c9106a48305c1a2e0d97042b8255c16ae08d70f6b838041602088533d057e8668427a20b7d0c5a5412ba08950b89835cacf43163932909b484874209551f428256c1be663a18b45830c2874361a126d095484a5423ce2a6d0c5a54c5421ef52cd082a94a5421616acd0d4a842c2e46811afb95a84415d61a18b4a82a142d0a0c970f8b9e4844a0a346cab50c30043f1246a194e39b20465f66aa19afb83624551a0828a950cef146eb162a18b2b9d4842d2a7f2120508585c2fc20aa50f858222c8a420df3040582a1412b6179b10d88325a81430ce912eb5fc862d2a5f218f6a837547802) (ReplayFast.packedGroup 6 0x48b98f2e82dd411d950b9bf9c85a52c1730b750466502e61a3a226ebf9cc5a946c0d5f398534820a2de730bcd277853ce617b609fb04d38efb468425b11045c56ce61b9a0c75050652ce62fda31a0b99cc7e243ca617ed145650ce6dfc21688be9cdd0443cf15d3985e698984e2614d39b7c087b12ea730cc7051d82feaca73099d22c4514e61b3a39a0bc9cc24443c2d59398fc48794c10f60ca710d087c74113a1edcbf1cc30042e1a0b0d0b5a88e2aec7316230702558e61be609f3189c518e62d2a0bd50b6a9b0e43db94a398b4a837a4154a0d88b11cc7e2417ba166912ba570e612b6271cb61cd1064194d4c398600820f4168e08c7066387b6c10760a3b0b6d85a9c1b760bfb06a08362418c232bb045c53f66eb020d40bbecc794c1a9e16cf0b178e56af7b34e590b4a56f661b36085b06f98242c12960b8b14829ed62fbb31fdd1e7085be42cfa0878baecce1c4520955d9840083604662a17e0bcecc30041aa2303b2e6c52766100208310bc88360419b236eb1b8c8e804174216c5069182bc43c2546d9866887d4479615ad9841e8269c16ce2e1b11d78324c6fca0a52be6cc230c3c195cd992ba835043eea0b0d06668e414168d44d985ad87d6c1016090b0ff987d2c81b150d98b18828c481b308010bc4821442f222f34a7acc5a5412220a851b0359d6651ee5c20a3accfc841b017b598b18828c410a21791145a5cd6610024f990fee58d6618021695041e826ec15f609fb04d382d9c9102364b06c487ef414a60a8504fe87ce418c241598fe2828e2fcb31e8f058e85efadcb31ed5272cc3754780208e7057387b6c2fb60b472c0c5a966107a1e5304f185b8c4e8962598fa38e9ba84b31f89159a8e9bc2fb6087b065382f7412ba0d5d20905e1663ca60a53062985b8c510970598fc48794c12ba0d5d0519820a42dc6226ca7ccc20d4186a0a350b1a834041102173d2b4c5ae661466539915bd87ef2a73316950f2982bcc11e60a32aeccc2f6cdb3317db05738f00475dd5599bb98960848b331eed06675e666d3321694acccd26642d29699984528e36a93330ca52b405c66663de1fbca8ccc7e2417b632790bed85d7410f645891b2d820a2ad336299067494a64121d7a998bed82f6cd0316a998fc4821eca4c1729986498df92a5336ee10f9f58a66b43264991f428256c1be60aeb0b4a917a4dc3164998b4a85a14150a5b190f97831bc2f2a0a5122f485bac3dd617f3048587a2c17361e2b061885e8cf63316f9063c56c662f1216950b4282a143e5e0c6f0528917a415d616eb06f985fcc1296092b04ad87a2c2f560b9b061885e8c11a209f90f7c85be45d1a0b48b70cc5a143e5d4e198b1185e8aec331e53065382b9c7219461984c6824a42d395a198f269b0642dda5c190f6f9e7a41bc2161d0487570663dea396cb60cd206498330a2d25f89a064f31244198bed9e0663e8e5819a5908bd32d0334ce90600520663dbe163937f48258482d21f2f2f7487cfadfd31f3f197d9b204538e63e90575837cc12b63e8528b4837848822090eb1f4c30043f1245e90f9797ba41bc226db0487557a616261fbcb2f4c2a741a6545e9852882632f3d31edf0406825ac3e7e080b0bf685c7413163c1d1a7257ba63ffe1e4d317487dcc7d0a095b06f985a2c15d60a1b0b18831442d3a168cb174d45a43dbe0a2d26f8953a4121d4ce98608878441a8154e98bc4995a41462163106289eda4ced20df304a582fac16927e8905d4826a42c6669892bb4c5f6c8b116769854d8366ce2d17b698b4a82c942e4a091f0f778366415ca70710637959c493e2164304a5955a61be60a9ab2b4c262c1716080b048585a6c10b671698b218218aa2d31ef525149b9a282d30a510b188c1e413196e698bc48594c855248690b4587a2c1b160b8b06f985fcc1416090b04a587a6c12b616eb04358216c2da617a304c685a3411460c5104998cde290d317890b29828c42c620c512ed4837cc12961e9b04ad927c4169208a30b69836a42f460b9b0fcd85fcc141616eb04359f7c2bb5317890b4a82eac2cd60aeb06cd82034181a0b832354927c416927ec90637836a4d5920d55044a879942faa084735088291a8d53165306a587d2c2fe6090b04cd87d6cc01216d2a154c594c2d6609533094828c42c620a51062887cbc8e520df30b3582bac1b36080d060682e0cd5921ea93f648352c2fe60a8b280485b428e53178904a585b2c15567409358082d242db21ea904d4944a42fb609a705b39708468420c5335648204c69ca0dc505498247aa2535e491f16584a62d161e8b04c5837cc2fe6080b04a585bac12d67ec904068303417066ac8a514c5954132a17950f9f87e242d2a16530f26993242d161e8b04c582e2c1be617f304058242c129616cb0f4d8256c2dd60cdb04b58216c101a0c0d05c19fb24e39216d33178834cc2f46098d054e8228c1b220a51266887cbc6dea08290b4287b64d5920b2505ae8faa4121d71c98b4a85accd5920a8534a45fb262f121ea90bae82d2418a21e8d064e83774f5931f2735088329ad5936cc90487970842fb6087b27708b534bac24410b664c7bb41bbe1e5d3b4096082c99316950518858c41b220a51062887cbc2d0a6b49048782c942e4a091f0f778366415ca707123a4d49c42fb61ffb164c5ad262ca65c210bed821ec148e0ca705739f1242d6609531f1690fc4bc920df306cd92524d29350090637525263f121695068a87c5410526ee124e0579262f12169504a582fac93e20b490637826a417527381068a87974123e0ddf0509835b2f89317890fc485a542ca61e532fc4837cc1296095b24f882d242da60c6f0f54858cc10526fc1051957e262ca60aeb06cd8236c871216d306ad87d6c2fe6090b04cd87d2c93e208a30bd150e263ca616333178834cc14660c9d163b556261b320ae53838516265f0a1e52bcc4c329c7df243f0b4c4c269c5c3623af3f108204c1ada0ddebf44c5e242ca61fff3a04831bcd11216d304ad8356c1be617f30b458312c10360a8b0bf5828c42da2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ee504929af94f7cb16950b5282ffad7cb08850be687f742ca645e5056187ddc111e0ba33472833a41b3630b930d2517962d2a69e50b5282b7ad3cb3c6b3fbc833a483ca61e5bd829369283cb4ba5189c8d3147d096ee5840085e24c54a09cd3ab28258499ca0931069882cc42e620949051b85edc3eee16f73672c240488014ce5b472913942c1e0de11ffc51396feca0a8f06f08cf1ad1cb1fdd0b2982b0c111e0885255c8c4e2fecb088536b29a692decb08010bc487c8c70e234d905688c0dc18620c510fc882d24abb2161504508cbb2facb0b4932f485b4adacb2a95189c535966c1e0800bab2c22141002178928b2824c41a6209490fbb85bdc643d51658b2994194a74a0cd30547833a494ca16553502837cc13e60a2d06df9901484c94a6599e38218c7b721f351e065099610026a050f4485a241be678a504a58262c870a080b06c0825ac13420a0cb832d801410c550658fee8594c15860ad3044782e8c19d20d9b042d837cc121609f304a582e2cabe14ba59f428bce4d40953a5acd2829542caa4da5051694a92db4b55890b4a53696552a660506f985a2c7d1a55f0bcd2c28b4119d59a5a4d29a696145a7084a4d2c33a4145a52a52702586962f36085b04058242c2c960b8b25525da96b8721fa2ab52c259c2ece1edb041d85a9c1bf65bb8a552c5a24f14a1e88a952d07c42f3d62a5a8fc93294fe497ca58bed97296134e0b67137753296133e1e5f0baf8583ce14a0adebc52c20042c620a3105608ebe2e14b73250bcf83784de7140a58b9991622fe4b08010bc498c9412620d310bdb87ddc2dee1fd705fb94c9418ee7325924a98312a64b1fcd3d4858c96b48a0c55052a859542f2a642505478223c1a1e7085040085a542f9a7a250b4282a14844a0c0f05078b7dc14a230370ba885be45df208c1133c5e896944a5a258bed82f6cd5094a2585238329c47327c2505ee50896cbf24bf8be12c7e242d2a1e5321f88e96412e6214cb212c2c942e4a40c5381282cfcc70a0bfeb812c3004107a67c50f1a824d42c7e08bf35628277cbbf27cd8b3e2c7e242d2a59c504ff85a7cd58a17bf32e285f6c148e23992afc92fe411de3a59068a88532cb8b0bdb340c9dfe4f03159c5a4e29c4143fdd49c5b562927e4b58a0def058f85f34ed8a3421386299b12ed8b09a70bed99b1610c660051e3a9e622b58b77f93d025ab16100217890fe694b8455b23bc51c0f889942c6208491f90828a4837222130650836042da23fc705f95c3162fb60b672ca258316d0325f44a062c25842e124344afa2d8964566a08c30b8682c342fb60ca7057388e6417ba2c8504b387b6c2d4e7378a1a2cc4e41bc209f305f9837cc2fe60d9b0bf589014a28a6b04aca2c294c18a60de338a2c7b8c418951458fee8594c2cc61e63059f82ffc1b7e08c3159a90964161a3a0f043f569163fba16533cc28598c3cc60b3f05478221419d2678504b08c4e41bc20bf306df85fcc2fd60bff312c8230c566a42590bed82c3410fe0ca70bda829b410ba0bdcb3c2c5f34d40a0df304f98252c17fe64052a0898e16e20a0c1ea1c2c5e2473722ed9171c858341352096b05a48202c5a8579858fee8594ca90a0ac30b1f8223c110a0ce93e4293a14b50a1ebea742c7f341746179b1e068202c7372220cad42d2a1413fd6a85b40c9e062950b169524fc9e814150a55f906b75f216627209f306f98366c2f9a0ba2aa42d9c141a1e08850f479821493f268193842d4ae4161d50859482957c2c10b1695228285f6cc4b23e07058782a1455b20a0eb382d5414110a7b05b5828c4e2b60b75050fa35ac162f9a2a94a582c300417b609fb0fa38269c96420d412abc962e43e7175058bed91412aa0b08852f02594162fb65ad8a282c7e2410f60ca738905a4168b12175d3b005c41675de0be30bed90416134e0b6716505781619d217cd2702da8141be609f33302c252c778a55f0bd02da06486427818b502c20042f12168b0625858c414621e890b44828a415820ca104d48f2c2c80b0c4b0b25837cc1016094b04c5957c2e00b0de30f7191082c00b0d9b042d837cc12160b8b3dac53fe6d7f21694bbfcd57e497f157f98600820f43c6a093504868277ad7f30a85053752fe62d2a16850542834bc2f9a0a513938577e611860b470fa38d354118d55f98be6997e678e238711a6c957c2b3f3170d39bc82c3293f30c3b18ea8e452a3f30c01041e858643c320a3704a785f3c145e080f0442833a485f26af8ad7cce754125d6af9849794be41bc239d4a97cd9ae473a962f98b518301285f309613a7c824bc118664f92a7c5d3e6cd7208ceaa7cc8b54167164f98b4a85a14150a0d8f0bc785f34e1f334d91aea543e6150a4db8b07cc5a54154a7f798b4a85a943d1d6f79bcc087f729ef3170d05869ede412420dfd38cc5ede6180263790b9c859841a8173798600995e410796379841e955e42e1a0b0d0b9c836d4eaf30d830fde555e66576083cb2bcc5dd478dd45798600820f4817223af0bba87dd44ade170cb0bccebbc2fb60bdb2480579e62db60bdb061d87b6c2fb60a3b04b382b9c1b4e3421253cc294c7b5e0c52a93cc5a249a621ec4a13cc3004107a08590fcc93f6298f31f8906c48d7dcbe71647985ed911e613f609a72ddc561e6107a1e5306298294c3e663daf0519957a4107a1ebd04fe828e4167157b986b987e4c194637e4bddcd4e642fa95bb9845c96c4419714bb996d68794ae7730bdd229c85f72c7730bdb04fd8269c57363aaf1df6536e62d2a0d151342556e6b0221694b2dcd5644197145b9860085e843f421e24b4dcc2874125d49b9850e85f5ae37372b90b4a546e62f420d40b0dcc3184147141b9840087f741b9a6761265c9dd84e4c20a0cb35cc345cde7146b98b0b85c7417ad5ab985fb85c743fad4ab9ac9882e8ae5731ee51de354ae6179a7130b15cc5a541a2a0c24be5cdbe041aa95cb9841c87ef2d9730ddb06b3532e61b9a67612d9c552e6668a087ab25cc5a54118616a50629562e62cc20b0cb45cc5a9c3f79) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b1304b885ac42fde0c53052987c7c10261f6306929cb345b420b51060a8b9f2e59b0d651f9089fd2c59b1f890f29831cc2cd20adcb666c5a54150a4f38ba66da33418c61ef7069f85bfc594a1f6eb466c7ffcce9a0bdf0fef85a543e7e1ef331c657d363ffe177f047f82ddc594a096eb3a6c7ffcd69a09773e2682ddad69b1fff3ca688714fa9a167f3e2685dfafa9b1fff3aa68dcd4cc9a454cbaa6c7ffcc29a22d922a6df13411fd794d8fff825bc3cde7c4ca4a6c7ffc2efe08ff2ffa585362cfe097f116c879babc9b5a4d11d38d0829c9b1fff047f8f1c412dd664d8b3f825fc694a1e6ead26cd05c474e53813d105c93641c231d11482943641a5d7c4d8b4a9e1341b2e08d705eb983e43de66ee131c65e136ff1a09a50f5b8793c1abe08df2ffa581362ce20be3145d5fe36e01a588d223a85a54f31a658d0f5298e328f1b16bb05dd87b6c147616a7047387d9c9441638da77093344ebe217db057399a34661e0c8d28c65963613fe0bff3f865e6362d2a428d0646878bc3d4a518d860093b8499a275f10bed82b9c951a430d1d4699a362d760bbb0f6d828ec2d4e448ca546c5d7416ba4e0d3a8682e22851b16950f1787a94682e23a72afa82eec1476448d8fb396582f11b53f51e00562362d2a608d0f1787bcc3d4a6ee0b046c5a54154a5f0cbf86c2b7c88195f0dbb8682b7cd61a1694bb86c5a54f61a4b0d358682ffaf61b169504ff9ac363de66ee0a586c5a54c61a1ef3220658c36ddc2440ca186c7e2410f60ca72efa5b436107a16833c065d4363ca616bb0f5d826ec3db60ddb0bed8309c11ce1e271d77824b4fc1b0a330b6e85b8c3d594e0d8fc4820f410e20a71041485eec10f60a7b0f6d85f6c147609470b138259c144e1ee73c2c824b49f0208fd05da5103617ee5ff4bc06c7a0c3d99580d841e8278c78ee09acb806c330c11ee0bcf04af87bfcbfeb74f512928346c2e361f1b06f98202c1216168b05a58382ce7eb31d1284254fd69a020ae6b1fac7d5c2dae6260befac5e7cfa695df59efc83772dbeb087b065382b9ce67155f595758cc3acbeb0c010b8682484197159f58b8682c3411720cb90b30824841a8141f58b94820a2fdeb17bb043d87b6c2fb676f585a3887baadeb16db1094988e28deb1f8905b387d9c6c3a17db051d8329c177631eca17ac30043f1216db0bdd8e7ba99eb161d1ab65d3d6e5c27d34aa7ac7f742ca616cb04ad82b6c755a16d30f6c82c0c7a4d60f5b17c8fe3281eb16a337d05fdd610021fdd048185c0c11b23a631a318303413820d80adbac5dbc70c224b118508e462a6eb0d9b042d837cc1216094b05c58c45a9aeb0a2d3cba5d5d6552a39b53e9a595d6127254750f1c5e5d68a0a51990bed87d1c134e4578a8bac2cd42e196175b6b29f4d282eb0a2d36cc83004107a0bdb0fa38269caaf20b0d0b8687ad4136a7198a53ac5e242ca61e950b0a87854fac97c7584fd8269c5e9a557934e05d1d6736a5084aa3ac200448de1fdca23ac5a543daa7490ac3ac5a54ad6a1ed506ea8f0043de60cf30b798239c15ce1edb0bed85aec2df60b4705ed8269c2f9a0bff05fb90ed2a76b0b990bcc8e2ba876b09ff044282b7cfa6a09612bf08aa54627277d924da8277c145a57f8a4dad86d4161e69a53dec586d618020b8906c485efc5e9a55790b1088d6aad6b16952bf282c24bf2a17cd325a95cd4146e094f0be782214fa6a09612bf082a94f34a5af8aa5ac79443cf164b58600820f43c6a09350bdb8267c2c7e08852bf09f4d413be0961051696c1412197735baec9bd92ae6b16532dea92cd415a608852d2a8aaea966b08852e9c88f1c926a3ff93e9acaa54d26a09551f428256c3eb60df3048585a2c3e9655f0b49ad8b849b49493584b09ef547ff22b1d0f269b8d4ffc27660b71ad70d410aa09551f428256c2eb60df30505828ac1b36082b3e1a82944e9aa3e6cbe1ac28b478e95c358400828b478ea47d505288d36470e2086314828366c17360c3106f985fcc2e42176b0b75957643e1a0cc104c655f56114255d8b3eac5c84abb147d59d3285a52f7ab3ff920aa56f56110a261f2eea52f562d160b8b06f98242c10b676a4beead27e45a995dd58b4a82a949caa55d4baead9d54171155d5acea8797ca54a5921056f56756dcaa71d530bc87afae3ab7e550b4a9e35410aa09551f428256c1be60a2b06cd98b5451de7fe11e3a82a1414a23037326a859bac5ab16953b309f356150a1685047785ebce9ab0a51181b9935618f216f905d15e356d1aa61790bdf5a3562f12169514779ff84150a3c750b378e1c4520a6355181b85d9455e967559a108294c18a6545531ac8378c162651812ccc58d561002169526d28aa54ffc23c7505428c0dc5bee166f0b9085be41b0208c1171d5c55647320bdd30aada4143f114155954a8e6d2fcab0801292a85e22dcab5a552e9c539563f1216db12ba8c9e43db61669180b569563fba1653056187ddc6ec552558498834c416621731367257156150a0d2eb62ac78d4126a7455be6c8277aa8ab0c010b4a820f4910216851a1098d6418a61ebd04c187ce42c421e58afcac7f742ca6166304b18234c19a616f7051782cfc167a0d530ba982214ba2a0961158e82ffcdfca4595117f836faab2b1f230b0a85fe28b2b169505f08c7442ec216e104f982fcc3fe63c0d0552837cc2fe6080b0b45828ac15d60a1b0f6585aac16961f6b05ff8a4142d2a489506189dc543e1a7fe10b4282a141b5e176f351082e8c6f467b18a44ac7e242d2a0a510628836bc796216850f548d7dcb90177158b4a82f4415a220070bb785b6418520a85197d9dc041b120a9f04b88aa4aba2b2b1d0be698054bfca7a1504f982fcc3fe60df30bf98202c2d160d9b04cd82d2c2c620a310bc4927c418a20b4905d18334411457a15840082ffce02a080b0f55825ac2c1a0a0d0bda87cd41b024ee106d0826842cea2d4d1549821fc153e1e5d11495c05613160b4b2af8580561b7e0911117f82ffabfcb095531705bf96139a1fcd26f8836faafcb) (ReplayFast.packedGroup 6 0x59038fee82944d6ba647cb881c20f43ca60d6305b185f4cc1fa169522fe82ebc81fa6bfd32fe9900c627209f307058efd41be6090b0b458366c3e3617ff3dfe82a14d6ba1f6eb201c5ffc2d2a1ef31f0e82d9c2ece17db041d8329cb27208c70bee83274bfea61e5138a82efc17065174bdfed9bf4bfea0bbeb5fec2e5410aa16551f428a95416b61f5b04058242c3fe61f4b189c94362cbfb0a1d0bff517f62d2a5ff505df85ffc1a3a1685337e547f61a36171b0f8d837cc1016090b0b4582d2c1c1650fcb37ec30042d2a1ef304298230c12ce17670f6d820ec2db60dfb0463967d2d9fb0b95042a859547d0a2a5505ad87d6c1016090b0ff987d2ca1fb31392af8583f6bfea495ca07ec28ac2c560df30bf9827cc3d16577d989c9ed62cefb168b28de921f2f6fb16950f7991bd410a54b7d8b4a85ffc3de6085304b387d9c3db60a3b0b6d85eec17764410b2bec30042d760dbb0f6d820ec2db60dfb0463822e4cbea7510bf3ec5e24fb5a0b48b73ec7e24145a303b15f6820a2ccfb2ced0600519f63fba0a51243e85a2c3d16098b05c5837cc2fe6080b048585f2c2c56169b042d991f62d7217a3043c87ff42cfa1642a43ec2004186216310b909576411820cc121de837cc14560aeb06cd821e48bd217a30b5c8253418561f0d0485833aa877b17cb0bb585ae410f2162b0f1585fcc12160b9b0f7585e8c8bd2094d0f865c6f614a251bd840085a2c14560d9b1aea830c42f4617510b7c9576411820878bd5ec2d6cc5b95abdb15e837fc2ffe17d7045f96cf2c57b1f890b4a820f43ca61ef32e9e918f4a6ba4f3d04e18370c178617c3056b828b4607632f515f687dd410523a15058653cf618021f8933ac8f81c15221e91321e56cf6145a6b3dbdec9e892967b0ad10f91830c418a2699d2c1e85e22ba7b0c01041e878d4126a0c4104de8277c1a1a0b4704638331c3db6083b051d823ec1b76176705fd928e4c9724159045c598f6152a43c0a31ec30041bae3d5b04b385d9c3ece1edb041d828ec2db60dfb05dd8be3411722d1d251c590f62fb60e070633980f2b07b094b0be5824ac16920ab92aca580f62d2a0a2d22c488e641bca227aa7eec20042e4255d905a0828b4f3b17bdd8b4a83754150a168530ee8252c1696174b06f98202c1416168b05158366c2e36082b12929fd743fba0d2f0b5c82944adb961ddaa6e82dbc9ff20a970f3787dbcb5ba4adcab6ec5e8c10f21ffd0b3e85af2b5bb765d0b8e823ba95bb166f058e935d411dd62ddbd2e90e741aa97cdd84fc85e8ab9bb08010618898043f2257d4aa6ed4d7412b60b5b06f98202c2d160a2b06cd87fcc2e36724d3faedad74135e08af05d782abc2f5e0897065785c74f86a4df0b5aec29442f467dd9061854d76107a1e5338ae85ef41ac60b6306e982f4c1bae17ff0fc985c748dea765d24aec28b4177d715da32e826bc115e0aaf0bd78225c2e3a565d3b2ec7bd4e999565d917f832baccbb1f230bd15197690ba7a5d8bc487a542c2a0b4904289317418620cf904fc831e44df217a2a62ec7a2c171617f30485858ac10b60c79057c85e8a90bb16532fce82e2c54aa090b0fb292022bf3b439d06aa82eac2f56086b06f985fcc14160d1b0b1587e6ce73b0a510bd19a87479c1439d8bc48594c3eca17650b6982d242e4608d1061882ee468da699d92dc85e8a933b1f890b4a82ba43dd20828a0cec20f442ce3dad065c5ba762d2a1fdd0fff87a94945a16bf3696858e411865a4d2ed69707412aa0d950fca82954520a094b06a582d2c1be617f3040585a2c145608ab06cd85c2c1a5616ab0f2d87fcc2e56171b2c0e85ac4d23a096f05428cbec538e6c8106c495a94f1020971325c8294c2fde08130fb198874148a16bd15568300c1b89691d8b4a87ffc11f2736d0b4285abce43a17ef0f429487410fa6a1d330087f442fa249d90f8f5a8763fba167d053c5c876c43a521d9e7085e8ac43b1fdd0b3e831f412895c1d8b4a87ffcacda08f939b685a142d5e681d2c0ed1e341711681db80e91e341b11701d860087e2414e263ed0ba487bc485ea0d413bf6c7b6c17b60c3b168d8259c2fb60a3b052982b9c1b4e4c20b1f6c30043f121fff2a768350416420bf10f8f82054bdda42f5041487b6c10f616bb0bbd85bec12ce17db25b657bb610021fff061487ec42fde096506928a9546baa55d90ba0830c411a22da104a587d2c1be6090b05d587d6c48a954ed860087e24107a16db05ed979e43db617db19a385dec2df60b4704b3821ec14c20c610529820a41a1a1f390fd887bf43cb14b6d84d399d52e6db5c2113038cbecd90217db06c482e243f0e55ad060087e242d2a1e530f7882fc418c20829045c87ca41bf617d5041d82a542ece0a73325c559b62d2a1fff04b79b334150a17db197d8a71c2d8e08270b9383624171256a5325c8294cc59a706d2436511b61802170d0586878844015486db5169beb2e0db0c010663930e41476162105fd832e2df5b088d053883004107a0d41261c8218414c20c6136868343411721efd1fc585beafb5b0c513380576b63f12169532d682a14acc155ad85388989acb5b1fff04b79393470e234d9148294cb4100216950fff87934fe5a086306cd82e6c3f360df30bf98282c2ed616eb043587c34995a16850b578c0dc8bd217511331532b63ffe35f7197d8a71cd9027701263c966643e3e50b90bf783494102a3a6cbf96c30043f1216950fff821547d0a095b06f9828ac1b3674d50b5785a148d41532d84008c28414622da10ba891d62da5b169506ea94e6411ce0ce7057387b9c3db60ddb0bed828ec2d7616fb067d82f6c134e0a7b06c482e24f3320c0136668ae6c7b0261b8b516c20b4fc714a2dafa6823e4c85a6c2d29cc82b9c2fb66cccb616c30043f121695054291a82c85b16950fff82e0c148608430bc1894941a360b1b0b8d87c6c150a6ccd06f985fcc1016090b0bed85a2c199608ab0f6585aac16960e0b043d82b9c520a31d129cc858c4146232fb14e38354481b20d8905c49e204ad4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d531f4287a2c17162a550bf98242c2c2a08153d2e832ac10b60b49155685abc15ca17ef04d89b004a4394c338fc485a543ffe168b06259a8146baa0a31185085bb42d5e0d510ba89b2047c0e09e5057285f6c105217ef06bd8f8b419ba096904b887c2413620db11e5850f4e3ffe096f366685f6c10f60d7b0ffd82c1c15ce081724e99854c2d5d49d38fff836e481fa6bfd0f5c9bb4cbea61f1eb769c5e2485a60df304f98252c2f9631390b5c9ed6454aa0c1505a48214418f142d38b4582eac15360d9b06aa830542f461fdd0b1187ff41c0a164306a89a874146208510bc88358479615f538fc485a543ca60dd923e198be41ba22c6d051956d4e3ffe5d5304b79393470e234d9199c9f54e6272532caea9db3342fb6087b06bd82c1c102e695304aa8fa34667169538fff9854c2d5e6bfd30295854e3f12169504f28f8b4b0a608290b51833741ba20d730f8983814120a09690b3c82f64197209090b7d87b6c11756c538b4a821ec148e0ae724ce9eee288a75c2121619b08ab0a750531f165a14e3ffe16bf3829c2f34929950538b8992e4ac0a717cd067498792ff2717cd3aba57e4e107a23af29cc8debc5a355793841e955e42e1a0b0d045c82ad4eaf14b93846e9910ae72727e5052954e4e3f121fa9070450e4e118616debec9dca6418a55d9385c1832d45cda170d06e38376c2e8d45938b4a8277417aa1edcb4c9c24443c1d49938f6d85b6cd03151938f4e832d4149941938f2e982e2fd270ae70bed99a4add2717cd31fa53a4e2d2a1e5318ad99a4e17b668193e3a5ea4e3f2a290504a585d2c1be60a0b0515820ac7cd97c93856887c8ca6ea17a2a649dd08c6d6a45e8aa49d584c3c621eb72c495e24ef89a1fd6ac49d8c4cb62616a70f538269c3db60ddb0bed8251c2c4e096704f382c9c3fce087b05739ea8ab6273421298982b9ce62717db300854c4e185a5512b189c7c9c194e1edb0bed85a9c11ce0b672fd05544ef9865fa104b38359c16ce17670f6d8376c2fb6083b047d8349c2fce17a70433837ecc9c55613b00885f6c10f60a4706538319c15ce0be7040b9b98c12ce0d670bb387b6c1bb6083b0b6d823ec1a4e16a70f1385e9c1bf64ee305c19f78c182e09b70fdb833dc13ee0a7712928346c2e361f1b06f98202c1216168b05a58382c110a73f4bef1d538c134a0d9733715378e3fba16bd0b21955a41a3545e392928fd642d1559e38b2b87b7c1b7e1ebf058791f5478ea0ce935fe9bb8ea3fa6b82a771d8fd4b5c609a53371c367c11be61230fcf56b8ee9c60c010fc48794c3e6208b105589b38c12ba7e0cb671dd8642e260cecba71cd084a9c70c2d3271c30042d2a083d0f2987a8cca021e5d346187b4c2e260ddd218683674192a0d730fa683534194627050fb687ef414120c090596834b41a820a39062c82ce417fa168505115558e12b60d5b05ad837cc2fe6080b04e587b2c2e3609390f1c88f94e98609d8b731c794cac4668630fcf8595c3dbe0dbf0f5f85e7cf9866c2305879918c14661e5304429518c1706522305295518edaca5422b231c5c4c18a60b830442985d2d0c708010fee98e8c106a0c35051a858d43f2e1e9f06cf830fc127e0d010440878f42e7a7cc336118243c110a4c22b1d1c20042f1261a304488365c3eae16d731fa9f30cd84679a392928585c1a360df30b459468e110a3758b0d1de28c134a5fa10b5387a9c3db60ddb04a38589c164e7aa386008794cee460a333b0c85b8c133a7859382c8214c2e860b6d055687ab42f1a1e2105da5e28e8a460b831a1087a9c1b4e0ddb051d82c9c18764323309199404ee4716950b898257410a60ddd218682cb4192a26e30fb654c8e3f12663d041450c8e11be6c232c3a82a3c110a0de106749ee0cb6e9452386298294c1126171328918237cd4b15123bb119848e2d2a0d5f210882214150a2ca504375d88ee4461e52ab11c305c136e1fb7067b827dc14ee4a23844297fd2e4470a332911c5ccc5c896223860087e243e620b89041b5b08e5a9a5e4ca611c33a4c5317423948298a62a8470c773efa5908ef89a1ebea211c7e2411ce1ee70f6d828ec3e4e0a7b18fc5808e3fba0c570fdb87a7c187e1e3d161a9e234e6b167c38fe697fd28f8716950542837649b720907068387b6c1bb616fb0f53955e411716dc38b4a85a141b320ae53e9c8bd328b8708592e5c822e2b38717db2c9c9141293871f190b8c8a1baa3870bd9213c5870e110a0ce925525fb0ed0324d74af61d3b0c43416ec3b6f885a529d8717bb043d829ec3db617db051d8259c134e1ee73d105cb0e2fb652c385ed9f1d2c587161d3e2650b0e708a7cc38b6d830ec3db60a3b3fb05d30e10021fdd06d082364181a0d7d0b5e5a30e102e40f53b0c5c30e10020d8105d88328411117f4386cd8216c1be6090b04f98252c171620e0a3a1c200415422654ada1d49e42d8a1f71132a5cd0eb8861694a9a1c2b94550963438b4a834541bb265430bed821ec43426da53ca15950e134e7e4331dc5e50e2d2a1e530ffd82c1c148e0ae70f5c983d42fa97e438600820f4127609fb04c382ce43f820859068887ef4192645b8a521c30042f02084106888d71284870a8505b75f10e2df60b38ae21c2b941b325270a621c2ce449325938aa21c9e042df564438b51835ca88871f890f29964e4b7064a24a421d7fd4a3fa61e505c18a79418a609670bb387b6c107616db0b53837ecbb057b83a07a99402b7071f1d0bee5ae0e81fa7583189c827cc1be6168b06cd9ad72bb075c833ac19f0d4f50575838fee903f414a260050bd1858c43ffa168b0f4585af41be617f30b3e9a8742f96176b04ad85bac504a2f550b5c5ea0e197255033941828b4195d7283a9da820f2a50716310518831443f2246d8ae41cc4e413e60bf30ff9837cc2fe6080b0b45828ac15d60a9b06cd8236c1a560b4b0fe587dac16b65903055c9f0d43fba08b9065c82564ea0617a30f918f3843e1a0c7d053e929d4131a0bd113005d40eca0655038516826faca07083d2b5294ed41a5d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x739b84a588e341be61f730b4582eac1b360d553e6e828c2ab37769b314d8252c1be6168b0b1883644f0361695059285c94189e1f8f0572836648e91769b8b4a837a443421ff7043d82c942e4a17db06279cd0c3f1d629ba64d858cc445a5c9b86f985a2c93e14c9b8b4a8794cf0360b250b928313c3f1e0ae518ad9cd0ae1374c1b388d9786c12c2541b06f087fdc2e3a5d612e109b204538e0b8906c485f6cb3321fb90fc7828ac1a4a0df306279fc042c662c5aba8dc5a5413aa168504c787f3482363c2506f09e06ae2374c1b290d8d4b44459411b8fca9306c52095e1bab0d87a2c2fe6162b0fdc5586e94361788b30dc88b4471a0df305a485a2c61414a1b8b188c2846829521b8fb987ee42c5617f30bd59e9741aa94c1b9a968252ae8370885340d5506e2d2a0de906f087fdaf0371ff72c0dc5c74f899681b8b4a9e7ac2d4a1fcd050e91faa8037169531a1837641a2a6da51a108cd14f28567eb85928313a8fd765eb067483784de721eed0667980442fb61e5d346190c34171e38610f54892c4723165ebbe2687fda8bd7218715495e7ae2d2a59eb8b6a9b342d3d70dd932a1527ae10024d652b8883602c3d70bcd2511507ae100217890498834c4a6494eebbe2682a3aedd71f3f05eb82ffc13fe1e2f220685efad5d717a30b1183012e5d71f890b4a8794c15ca0d990bea93a4c1a2a0b1504dc820a412f21e790b9497dac16660cc52abc8be2c110d40eb85289f24afed76ee3302957dae3f121e5306cc879e412f21729059983314110e0c870f6d8376c2db61efb340c8fab2fad716950f2987ffcc2d61ef30579823cc2eee09cf0b2f829fc3e3e16bf3f49828cac2d71f890b4a8794c3ffe6cab0bbb8273c2cbe0a7f0f8f85fbc2d7e468b33499a06411861e11060885f6c2db609db061d979e42e76087b0ffd8381c148e0ae7040b87b6c1bb60a3b040e826e42df6088704b3832ec3d0e0da72ed582d5415ca16e50f7285abc10520a33230583374ad155dab8b2987ffcf5564eab0b579182ca3161695041e8794c9d260a330faa94e4c3e261f930f128378cb9714eab841e8366412f21fc32e5c82ce2f5571f890fff9814ca3fa75830b57836643cf2530b059487942d95748ab045b8213c17de16ef0677837bc1a3a68abaf3c9a062915716950f299c4ac149e0ab70b8f8787c163e0d1d340c8230c182216db04ed82f6c18762d1b0f6d8376c2fb60a3b0b7d8211c12ce0cfb043d82b9c1b4e0a5310d0961e43dc63d370bea5c4aea7960abf053b8233c3f3e0a1d3259830042d2a1e53065782b94e6860d992b3885f6c1706173b043d87fec1c0e0a47065382b9c888621a104dc879e42faa097906c882f04162a17150426858c4d6961e512880828cc2d160b210614821742c660df32a7a8252c11a231aea9e5c3004107a1e53068e9072c2c321e1906a785b3c11860b390b7d837ec3db6083b047385d9ce7260c52a0e5d6b642fb6173b0ffd8381c194e56cb846187844182264b3060087e24107a1e532865821942cca0db7066485cbc1a820d99061d8b46c12f21e79051d8324c3ca20da71e765432e3f1216950f29826e4d6961f1d044e82b24155e1edd0572836642c5a54b4b5a5c30043f1216952f3c835043e620cb10fa4834dc15ca0d992848825e43cf20c870f288376c10461fc306b38831418a5414b860087e242d2a1fff0b2082a443d2217570f2b85f5c3d2e16970f7983474b5b217db0703992cca6860896b625c20f412ce17670f6d820ec2d4e0dfb22e1832e2d0971fdd0fff9342c3efe177704e78597c107e0a7f057f87c7c2fde16bf31dc8230c2fb6173b043d82dec3ff60e07052382b9c102e09b929cc9f22c2d5e40fd23058218c2f461ffd26f182944d439518b8b199c022c31709670bb387b6c107616a706fd9da2e595e3becab45c7c4c9c320d72a345c256c16b61f5b06f98202c1216168b0ff987d2cfaa57c8b8fc485a54107a1e530572836643cf20979065c85bec3df60dfb0f6d8376c107616a7064385d9ca6161f55059482fa410d26b0b051987c4caf716b0b86008208c423a71b8a985c7e242d2a4e930bea9c6e4162a41f4a685c5a54b0160abf04df829dc119e09df0fcf85efc163e0def31dc87bcc2fb6087b05238329c15ce21a1050e9682a8c170d9b2b1c98012b4171f890b4a8794c538e44432a319210c17061f13051987b943dc617d5052982c54ef820828ac05dabcc13e60e0b1e38837cc12160b8305158366c3e3657f339ce9cacaafe747f339ce923ca8fe761f336f982dfc125e16df0b4f94b0c2fb6087b10d083074b6796df38b4a87bcc1a3a71f306a78d71413f617db06539e694888571f3b6399ce74eb6561f3860085a54107a1e35049a82e7c117e1ef3068e834343e8e5af38bed991cad5e70c01041e8c4e4c96672b324799edcc3c6a0935045f827bc115e0d1d046183664197275390686523ce2d2a083d0f298270c2f860dff040f826bc11860d990572832e468ea0978bdb9c30043f121695041e959cc2c32091906a785e04125e084f06c78d7143de60d1d057287bec13f60ddb0bed82cec140e0c8706539110c3cf225850b1685ca43ca156738b4a8794ceb667c730f79833cc2de60b7f0b6f85a7cf1660a32be39de1cc1a3a6c739f038981c2fb642113239c329c145a4442bc39c7e242d2a1e5305bf8287c2dbe169f0bd794b0c15ca0d991e1685f6c9d261ffb07038291c137217d536e1825e4162a0b330414957e42e520b8332dc83312eb67169505ea83354e3660b7f050f85b7c956617aeb8d9c7e243ca60d1d06468f81c2fb60e0706339aacc14ca166504e985bbc9622172eb559c28b4b2714ab39e1688682e5670c010fc487cc4196217f7045b834dc11860d9932dc94242c96731253ac19c192f16772c30573562ce2f9a43d30bc485a543ffe793306f98332c11560bab26198c4e419c21ff306058202c14160b4b05ad87cac7d0a0d550b0a82054f4ba0b49155685abc15ca17ef04d891c42f26717890b4a87ffc13e6094b05958346c12b6) (ReplayFast.packedGroup 6 0x80b04f98252c2c9633392a085199e172a095505fc824ac1a560df30bf98312c17e60d4b2a085719eb08e5874b633d569c90ce6326ba33c5bec1bf61edb041d85a9c2ece5960b433db49c127148679f0385f6c944a549306f090c9cb0ea2525068d85c6c3e360df304058242c2d160c4b05a58382ce7ea08010bc4824c41a6272071a0f5369e17c6618b05295569e1002178904489e68cc7e959a784b09701c834e1f5731fa9178c7a3141a78fee8594c964e0a430bc18210cb64e43273b9382b0c3d861f770fdf9451c9e4e7f43117282e542caa6a0506f9827cc129616cb04958d814582a20e105fc8262c494a1ed9040587ac419e2164b1a0f53c9ecb8e0d6ebb93c20042f124a230498834c4b40d5b27844787f5ccf854b27ac3a90c9c111e63278feb97fd2864f1eed0fdf859dc94456d27bfba9558a9a4f178904cb85adc129e099f0f2f82924af8e179f0fe693f1cfc4e4127858498b0afc4f160f06749189cd04e1eed042f9609cd80d46278b9282bbce20a58270f76961d44a4a0d1b0f8d837cc1216168b0bc58312c1c1651a30b1887e44e1855827aa498217ad04f587512928346c3e360df3048585a2c18960e0b255253f1e1bc277c7b1618583aaf8f4d7533e3d3b84d03147c7849782b7c3e7e1e2f05eb82fdc117e09ff05ff82214983217bf0fe68b29411de65c78b1c9f31a8b8f4c1906df5e71e86721e88ace3c5efcd38f1fcd22065271ec3d608ceb8e3dfe4c53ca0d1b0b8d87c6c1be6080b048585a2c16960e0b3a3a51b1e10167ac785a58a412b58f080104c09801c3e9d72c78fa58fa3412161f5b1f425f31e2d2a74c70b529531a998f46190b465d31ed18e54c785fb82f5c17fe09ff30f55631e6d0a0cb8b463c5a543ffe5f4705ea9b344a80d40c7859285c9419dd5f47840085e242d2a74070f799d51c11221f570b6b822143f9a63f512928346c1be6168b28d18585c8d727c4cbaa3d811c3eee08850fe69611cb4aa0b833f239606c111d514784aa8a414618a22e4bf23c2c241bc20ce9332382874c48e6446b323c5954164a172511728227c3fde460b36d287abac48f16953502837cc13e6744731438227ae88f0cf132028dabac88f1fbf31899584c967158478b769411c3dda53870fdf5411ec846088eb023c7f742ca643070b318798c12c616f7059e822143f9a43870b7693bac970f1eed043f94e1ec02256133e0350e1ec60e0b0906f0833a4d60e0a1d3502961d41be60b8304a585b2c15560beb294382a7cb6860c151c50830a4b50e087f318993b0cac264423399c56a1e19e2096d1549859d42db152878b4a98a1e3ca60dd9068a911ec810e1f13064993344d4b20a5304b382d9c3db617db04738329ce3f60a32a043c314c12ce17670f6d820ec2e0e168706fd98ae416720d4506c25ac1e164a1725054f9006c183d6307ac0d82a3a860f08010bc4987ac12620d31059885c04110a1fcd39039681c3fae5ab92c3a82e0c4a4a42bb260382c6c18a60cb70bf98204c3d9616ab132a8aa4ab40f0b0911098a99483d572078b769e24c3dda5c070b3b5f01e2fb64a24ae03d524cd80f731325125301eadf61694ba03c7ffca80f0b5705bb82214e0a578078fff9ba743e1d68078b9295042900f1fdd0f57836bc2d796007840085a543fba1fff0bf487fa410320c19050c8245c162e0c370b1b8793c169e0acf0f678373c179e082f061787c043e7a1e2f0f799d06c170616a504429d46cbdf571fb8fc485a543ca60be50659987c2bdf71fcd337d835a419d2781aab7dc3454cd7566fbb21d82e3cd9a26f7b2e3d825841bc26ccd0ffb85f6c2e3a42bb2eb0821ec14a60c5314e382e24b3320d890fb18204c2d621f8f04b89596c2c8a45eb06275bdee2d2a16552cbd9adec3fee0b25062796dee1a2a447ab5bdc5a543ca6171d2e1090aec14a617db05739b14c1a2a08950627828cc1a4a1ee30fc7565ee2d2a0b5528bd82c24b035517b8fc485a543fee0b250b928313c3f1e0dd905729a7ac2dca17db043d87fec160e08290f5c87aa4180a388d270c571ee2d2a52bb068a99aec3fee0a1d23dd511ee180216950bea9c1c4108e0a470f6d85f6c2db617070b439b334d3d60d850fe0946e4ab7147bb860085a54bcf269bb0bea942e4e0e20847052387f043db617db06a085c1c2d0e69eb3e1d820241b0a55b8b4ddc7e24ed764cd12acc820a42fb608170bae9d8643e266442bb5dc5a5413ca3c24b35dc5c7485765e7906298b5343e2643c13b8054aee189e4cbb3c0d50aee12ce1edb0b6d8b534ad494cbb9e1285a54143a553b05aa827941bca75db0fc4821ec2d8e0827040b8f8b4d53208290fae934ec3d3a68c304468f5342d460dd1066787b3412e20d730bda85a2410262e0f0625534ee3dda68c30667554ee3f1216950f29956642fb6087b0f3d8291c15ce17d5044a87c5414667381041485e741852392d06f985a2c1896163106c885aa42d621e5d22cc87a22f8770c0134f5837641b0a08250bd08d912c87708f931ad879942f2a1e9536689636cadb61ff727ed8313c784a0a1d26ed53f6e2f121653109a837cc2d1616311850878a416920d4b11c685fcc12a616ab0f2d8ec5415894ddbaaed9d76e2fb65598aaedc5e243f121695043d87fec1c0e0a47063382b9c137217d5058a9d36c1052163306149986aadb7171d2e1085f6c10f61ffb07038319c15ce6c5304dc8f094e9b61633111688e34b93574db8fc48ce6c6c76082905ce8ceeab1b71f8904b0837843fee171d2e1097584d90229c7285c85f6c17120d892b2d829a43f0e0971041494c8c2f6239471f8358d6ee136098f3d2d82584a8360de10ffb85c74b8425d6136408a71c2fb60b8906c496664ef3616b104b887e3cacb60c4f06928bbdaacb70c013b8082fc47c997a5baacd9b3442f12739b3c0d93e6c3fca08150b0a8313c16927f9b0fc7826c4108a08ab0655837cc2fe6084b0525974043d121eed0b785fe6e2d2a0ae51bcc9cd0a9f372a5524f85de6e2d2a1fe5040a9b14c189e09e53b80979e45a99))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9b0b8d9ce72e59f08010bc4878c412620d31050b87ddcb40e589321935533e2d2a68cf0f188285c2d4a50ceb467d033c55da7f4f2867d61d4a9264326a067c33dc94457f4f866b9d3d2be9f0a173c495bd3e150a74cca7a7c335c9445774f8674837843dda35d535028262c1be6080b04f98252c2c9679c6a1a7c8684b56d7d4f9e62971542d296d4fa43e919f497a9754f8488820dcd031654fa0759f0d28a9f0b95042a8fa1454aa095b05ad85d6c3eb60df304058282c12160a2b057587fcc105608eb0fa59093cabe16a4f860087e243e6208b104c4820da849f1695054285a14a89e0d2f0b5c8ecd2a89f080124eb9bb5cf86a1f0d05e885d44131a0d8104e09a4c2809f467d1de2921f2bf1f0961060087e242d2a1fff340782a442d221e9104c882f24162e0c570bab82e0411921ef305169e4e4161208c338c75963ea1f21694a2c7c794c2e660b330b265a63e3ca60c733e475c63efd1e58210bed8209c83257e8f8f299723c2d4e1ea704d387b6c1bb617db04b387f1c15ce0c5305299e1642dc60a333e47c21cc15995c8faa079464c891d4c8fb29c88e62e91f1e83175b87cb43c19448f8b4a820f43ca60ce90be69f4d48fae51fd367e9eb24152e758305428225cda1e16e304f19c83c3f7a2e1b0bec85f6c160e0ae70502820143ce60a32b687c5a54b94a0a530bed8259c1ace0e0705838319c15ce1edb06ed936e42e0e0c270f9d8321c3c4e0b8504968b56c3ce21ead113d9824419aa0bdcb907c20f4984209e3067387ef41bb617d90b418341c1409540f84e382f1c3db617db0473973dad01f16950f2987ffcefee1ef30579823cc2cbe0a333d4c82b9aefef1f890f299a3dce9ee4cf72a7b831942cca0d9f051690e4cd03216db04ed830ec5a361edb06ed828ec168e1f2704b38341c1b4e0a530b4a820f413c61fbd0b418260c3d067cd90f9685f742f9a09d523eb8301410dd4af78b538269c3db617db0f93821ece2a95cf7970d93084b9494cf78f2799f1ae9ef69932a7bde3dcc9ef21a13d4c821eaf1ef0a2d2c7bc9254d03168f78fff8597ca1ed70f7848887c3aa1ef08c32a3b9a06281ef0bdb1c229e9dabeef1f890b4a8794c2faa16e5057287b9410521eb905198374456d97377853d9b20414761ee729cc5f5de2fb60ae729cc5b5de107a1e530b538239cd73165778b4a85b54bd8579778b4a87a94dd8569778fee8594c8f8e5ab7065e82af42cc61e63046985b5c2dee163d06a9991dc8b8d7a77841e8794c2db60c3b168d87b6c14760c930f898259c1b4e1fbd15bd828caa8ef77ed0b6d591de3dea1fcd343b9049c151d68778674837842c7268e725c385dbcb0ea4e970b4587a2c13160df30bf98202c13e6094b0bb582fac159616eb0b0d8592c12d66807060f996dc10fe54933882596de100217890fff95adc3f6a0df50b3a87c348bd20d810b4c87e446ed62d270b1485a72ad6f080104b6823c4430a080cad5bc20043fba77373d9b87f54106a0c35051a858d43f2e0bb70ba787a7c187e0d010440878f42e7a0885064685f34c532735906748243c85ae445328c65dcde2fd2164f05a793064b58d7b3784429acdab66f17cf27935acde1802083d26939a8dc3c6a0935042b85edc2c7e593704e6928942fb61f4705e69d152b26f6e372ffa8277c145a4a250bed87d1cfa6a09612bfc5b8de17065a37251285f6c3e8e1e0d25118277ab46f4a2316625a8de1802083d2feb858643c320d17051b85f3ca86e4c3784e69288cf3495437a51285f6c127609fb301b82c24948608c32a7c540de2f9a71c6b01bc203c938e09111ae257f5ef1ce17cd260c9735aefaf0b09059285c94dead47d786749b3f4a3fa60533bcb85a2c3d160d8b05c5837cc2fe60a0b04858252c2ed6095b0b758336c10d6085b2ecb5275e15a26ed7207592cf41716090b042d99972ddaf0b95042a8fa1454aa0d5b0bad830c42fe60a0b0528834ac10560ab92e6e50b5e12226758be6bc2944f5255cd78b2b831dc3d7e5ce70584833a42c7257570b2a826542f2a0b250b9282c7c1bde6f57200d859badeaf08f9342582584fad55757b2cb8f81cd90226070bed8329c15ce4a2522739518c197e0b8328fe9b3f4908608130f2693e5c2cde4a573ac1832bc82ae0df304f98252cbc2d415785d582bac14360d9b340b8352c2e9617f305058266c11d61f0d210b5295e62720ce106b0827cc17e61ff31a1a837cc2fe6080b0b45828ac15360d9b054585aac16961fcb3f3e9640c195e336d058f830544ad94f97ad4b9de5e9d2e313904f987fcc1be6080b05d582bac1b3608db05a587dac16b65d97a90e87f7418fa2f55253a83552cb2f0961368b859bca3fa6cfd3e9a82e0c9d2e0b8b04858216cccba7ac92d4b53a5e2c620a31185087e4418a217511e5856a5e3fba16530b4587a2c1b160b8b06f985fcc1416090b04a582cac2ed6095b065585bac19b6086b042d87c34ce2e17db057385e8c79c21723053e8bd54871216d2b38bc20f4134e0b67052987d8c17c609e306f787ef47f5a17fd17aa9378ada2f08f928fe9b3f4fa6a0b833ac1832bcb80e4cd1065f87934b3ce681706f9827ccbc2f176b0f4d957c43e1a1e8b06c582e2c2fe60a0b048585bac2c36086b042d9085e2f461fdd0b2987ff411460bb326f18254c1aaa0a7d1bd185a32d02f17890fc485a542d160c4b05d58366c2c620a312af88314417e60c0b18d785fcc14161ea906d482d4413521ecb0b558796c3e56082906aa9740413ca6f811aaa96dec163d59e784008252c1a960b4b06f985fcc1016168b06cd85fac13361ff306f5858c414621e2d0fc8836042d420ca10bd187f743ffa508104515739e161e445306469bb84a31954e7841e9c0143ca544e7aa499cce2f1cf1ef50fe69239ad1cf08f934635239e2f121fdd0b2987ffc824e59a7363382b0c2d861ec30fab87ddc16a6088f2e3382e0c7c0e4f272c239369c2fb61fef057385c94e8ce08b904ac9459c5a720bf504f9837cc15d60a1b26635459e8cce22e506cd85e6c1be6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4704d3955e4b3f1a8018fee9801482d217a3053e8f383a003169504b082444d0327d350f4785b6c17b617250592947f43db617db050f85a7ceb060c070423821ec3ff60ae70bd78f0042d0a72eab6ffd05d412c26819061d828ec1b4e55790be697bfcfa6949ff8bdf9a71ca3ff0d05058287c14f98e08eeaf7fddbfc145a5d99340c5dbfe2d2a5f21297f828b48a0a17db05ed92bfe1802757f041e54bfe2d2a0ad5054285a1411de17af23eb87a3cf7ba64ff8fca9db3a89ff0b7305ca821542caa09551f428a95412b60d5b05ad87d6c1be617f304058242c13960a2b0455859ac1b3616ab0ff985c6c3e96767f06ff85ffc117e17cd22bf5d5fe13f61f4704d393de28aff1695367e87a3c1bd2617f307c9f3548f8d617f94f289494c1f217bf23e39153cc2f1767f841e8794c857e0dbd04e18370c178617c33fdf8a794736a169519f29bde4caea09390f1c82dbc193e081f058c825649c7e0d1504d78321415ca3e9904bc5fefe2d2a16a50be690efc17062525367e826fc191e55f106f482444c57e0b6f0542906fa877f1695367e8323c1bd25ff504df8230c12227d3534df98afc848569bf864782444fa6a62bf05b7906fe145a46f532be992e414a64a3905c48204c3ec656f53f7a9fb3cf1020c9f24f58207ac57f4fdd376b50afe107a1e533f9f85ef41ac60b630b4a902fc2d1e0de90f528f56c12ce1edb0b6d8b53496f940bf8be69b3f2fe7f5bdf2b1f987acfa7e633f228285f6c3e8e0c010b4a820f42d4a5ab7362a93dbac67f09cd05169518afa7f0c010b4a820f42daa09d510d085eec3db60b473f1f878d4126a09df3e6c8c4e4139a7d34bf1fdb97c139a55df2a31538fe100249c30fee558feb07e1ef53e1f983e4b56e1fcd18e88ab6489c21631226c9f53af87f16950b6a827541bd20d0f0fe68ab64b6be74c70507560fe2d2a16390b529ff7c13aa0de932ef88682ffbf16952d5b85a14f7be6e5f27fc822bc2f9a74d4bdefc27348a9d5bdf85c18268c53ca252531ef54f7e145a6e5eb1efc5a542d4a59df2d5b90d3c1bd26cfd32ef5577ebf1e6c80b2efc2c3c1a1e64f736405677e18021695041e827542d0a4cdf372f878d4126a0d3504ef822bc9ff21e0d35fe9586c168e1f47376b87b6c2fb60d510bdd85f1c4732615504665337e8a9e0b0905169678ac9bf0c010b4a820f43ffe16190f0c85c5c3c6e0d4f0b678273c3f9e162f049785a94143a7b5eb3afc2ce4a886434ebdafd30dce6bd5b5f99da878e4def26866b9afc5a5441b6092f044285a54c3d608cf046185f34fcbe09d5054285a1473aa178f06c7825841222080f06749797afcbf4c43359b5797ed7fa64b2b72fc30043f1216952f8f82c44152216910f4882644142e0b1705cb8315c19ae5a9f06b487d5419aa09d506f48785c2f9a485f25118795ad0bf2a6d05195217e3dea69af2bcf97e3cfe5e1725059282c1c2d2e65050f4b55e7ec4b217db070382c1c178e0827063382b9ca33e51fd367e9814cf33e0b79044b9ae0c8c160a973b1c85e8af33f083d0f2987a8c16660cfd06115467e3ca66e9f22c7992e4d31e0a32b74fc259c2ece1edb041d85a9c1bf608c72bc956a7ec3d61e57135a8acd4118617cd27379427cb13e5f8f0b9282c942d2e1e970f7195da4b5b1589f8f298e9bc2fb640a511cc5427e3c2e091105c4832b42e195f1f8b4a9d5bcb56e691f210f85adc2c9e1e9f0f2f927e4150a16850fd782cbcfd86179f0fe693f1cef8e0ce9189289494b0ea1eed23778217ad23f08010bc483204150208910fab927e4f43e16172b0f9fb0c2cad561f8fe69468c8bc663f4bd0fde5dcfbaa1657237a87f34d03e0b8331fa5087edede59ef36f793fbce64a0b0f3eea927e48dea681f257b8d082d03f22d53ff785f6c194e0ae7200fc945447317fef84dd87dec134e75d4a7f7c7f743dea1fcd3df7822f4a2dd7bef8b4a87f74c7de1e3d048794fbee6b26f4eb1f7cb2942d2a0a8538b78283adbdf16950feb82a14f2ee7dd5063b87f34e99959ef840085e2419d24f6f0f7a87f341bc27aef0f40824c41a621f772d0390c9c8ddf731336fa5ebbe2d2a1fdd0b29913bc117a1ec3051e834f4150a168506b787abcc88e283504ca9dd3a89df08010fee987ac106a0c35051a858d41a0208810f1e85cf4c5316f6fb99296b1a9edf576f399287b7aaedf732523ea8f1d418ee1ebf0be6914ba96df54e704b2837baa6df09f30ff9837cc1016168b05d582d2cf579756f90d0964e414f617db051d8269c16ce1ee726905c5befbaa74cca8b7c5a5419ae088f06f49a5dc150a674ca737c30043f127daf0f1887cc419620ab10f64833dc14ee526f8b4a85a9411865ca5052985f6c12ce0d670fb385b1c104e0ca7057387b6c1bb60a3b0b6d8321c3c4e0bbb27d79d53cd49d4faf8b4a92ee419aa08c5045b85c94191a47d7044685cdc3ca62a6d2b00828cafb5f16953ad78285c965e0c76bad7c30043f127b2f0f488335c3cae69af8b4a85a9411865ca5052985f6c12ce17670fb382c1c194e0ae70f6d820ec147616a706fd8231c177674af0f0b837a412220b8911cc822b42e1974af8b4a820f497720d6904ea9fcbc2e1a0b0d045c832e41b060dfd0fde5fcbe12c25f8f0b2a85c94164a1e9732c79052c152d7b2f8b4a9ccbc3d7e4b2fbb179e8bae65f4e2f0b4a85a944d42434f10d08f1d48faa49f93497833a48a5f460b35fe9bb8c10c5692f85878b5348dea0a531a1085d0c134e2f410bed9c5529c5f462f3b17c5a542daa7ca52c9c518be2d2a7a2fa6ba85a94b1ed6a2f8b4a894942d4a26a1068d87c6c869e0df3048585a14150a168b070582cbc4e6a1faeac17c5a542c1e482f86f49049ae05f1695058787a941bd25ce735e79bf3efbea163923ea8e1c4520a77352e1a859548a9d6bcf85c18294c2c7226a104b387d9c78ea47d50f6d828ec2db60bbb16a69666417120d8906f7825949d9e7ecf058f83494dd9d7ecf86008e96c3f116ecfa2a79ef729d9f09553b67ca41412960b4b06f98202c1456) (ReplayFast.packedGroup 6 0x16950f2987ffc4c0e29c71f0385f6c3ff60b070573b39848faefc6104b785f553cc356a5044a9008414a5ce618fff826542f2a17253beb85fbc12deea612fbb7198612ca2a5506aa82eac1be609f32bbe7a987c4c21e52d530c5a543ffe6cfd054285a1412decd410b5778986c3160a53062987b8c7a6dfc618b4a8799416aa58b32da97b1862db60bdb061d87b6c2fb60a3b05a38259c15ce0da72fc971187df420abf5fd0828b576021f27065387b6c2fb616db0b5387d1da0c316952abc92bfc2e1a0ad52582836d44e3dbfa1a81b82445ab82170ef7d0c7e243ca6af2104328319414ca1f9f0be6b9e862c72a7a18b6f85a543de616a54f50829542caa179541d0abd043c1e699306f4bd684a17216850b9782945114183a18b4a821bc150aada106f4bf9043c1dada1a85c93d65fc826992fad0c5a555e821e0f34c9837a4a17216855b9085cbcc4b271bd0528903ac2fb6f4a106f98329c13e6176b0bee87c34193aa80106c6b8c843dd6388139ce67a862d2acd212fc78783c1bd24f59285c821bc2d0a172f0528b8284145a62590bed8329c2fba0c9d302685bbc12ca88a17a50bb2850542a4a10ff991b1ca6dd82a18fee886d414fa3ce12dec85e8bd9430d9538de837cc12967a5cfa50c346c2e360df304059eb1ca379a4a1cc508a4150943094b06f9828ac1b36739ccc50c3555c64217ab12629ce73114372c7154a9a4d410c6290571907828610020b95042a82554d2622a55274b82304cfaa0c30d790d13fd9b8209cd0516a34836e431fdd32a79f0d4e37a0a5106f9827cc2ed60d1b0f86aa005c64217a339ce8f3843c560a7d048587bac8bd1e321840082e6c10b617f30485858ac17160a790618823045f45cd21fc60bf6031a431695281bbe8852c42adc10b4aae8042d4a7b371e3a91f55c9820b0f38179bf3c170664ff3dee94dbc12c22d4d139a85b6c17b60c3b2f3c87b6c2fb60a3b058f8259c15ce0da7040a8314c96de2a54cb10c5a5417aa16d510d0933458c01fa218b4a8249414aa09950bcab908417aa1f5504ea837a42dd221a1058787eec10f654630b9282c941bb617db05c1b1804deae0b1f0f4387c1c7c0e7c3b0b37790862d2aedc134bb85d5478ea47d574109518cdf9de82185c19bb8c161ec6013817903ace37a0df30bb58346c3e1aa80104b093b859f8217db04fd82d9cffddcfc1843d82b9c102ebbc10b5387b6c2d760b8906c496664fd9e25c6dde0c20f43ca6a3c1058f834941bde1ee306f19539c14661fbd05ae8ad6347833daf062987d9c14760bbb05c49fb3c1b11edc18b4aab7063de6c600e6e0c5a558c0216a552606d7062c72d5c1fc60bf9032b8360f952607970618021f890b4a820f43ffe1e35049a82e7c2fbe083f0fc08277c89fe86c10687837a412220aa5051695fe4168e1f47046387b6c2fb6083b0bdd8239c194e239906dd8f00417ba4a3916b782e230d830b097f20823e4191a1695630087bcc2d4a0ce90be6b93059a8217250457827bc2d0a0d990572964dc869e09e90bdd831ec3db6083b069d8301c100e1e511a4c793062f9a47d6d260c5a55e40284c18f799b97bf183c54178606e306107a16fb04b387ce414a664b904fe9c513e18316950674abd042cfe17cd367e91f5c16fecd410492826542f2aad4105576bd071a82b3415ba0b1d03ee8316d54ba06dd062f9aca81117265d062d2a09d52d12aac038e831695630087bcc2d4a5f1f04e6b35048fae09950bca9f0d4efadb3418b4a8357c2dbe16a50b4a85b7c2f9acd4123eb85cbc132a179556a0c5a14efadcd418be69fdab1a830b736aa08357c817dd5418b4a913fc13fe16a529ef715062d2a08df04bf9ef95128209d506ea82ffc145a7324c4a0c5a55c28221a134bb87bcc17fde141843d85f6c17b609a76e007f9062d2afd8104928315414aa17250592b3e05f48208df04bf85dbc17fe0a850f79afe04d2edfa418b4a8794da4820c33778082dfc17de171f0f7996bccb5b1d2418b4ab71041abe0d6f04ff82a143de6bf812feb771063f1216950f29b010410ca0c65053285994199216c9043785b7c2dde1e1f21c982a143de65ad906ec85f6c160e0c056820830456a01d04198a282a8c3db642793e21701062d2ac6010f7994f7b7f03169504ea8868410f67a99364073e061802169505cf85f7c167e0c4127fc829bc13de0d1f045f834541bb21ef3046190d3cd66e675f0bdd821ec2dd21edb0bed8d91412ce0b4505297f60618021695041ea26043c6a093505cf85f7c167e4ff90442ae6058b0216a5045f716062d2a08bf0f799acdb730321a10bdd87b6c168e08bf05169f3631303169547408237c12fe176f0542b3a04d0320bdb0bed821ec15ce21a17740cf0055d030a2d28cc73a0745024174c740c5a543fba16534580b3c05a9020ac30b3f835bc150a08850674ab2042f9a17a36540c366c10b60df30485827cc12960b8b287e68a062d2a16d510d0821ec2fb60bdb04d3955e488f1ac818b4a82dcc13fe16a5364090d3ba9031f890f29b42043e3a089d0f37bbc0561020b7f0b4a87bcc118616a506ee8ae64c8f1b0818516918e3a103169520ba82f542daa09d510d0821ec2fb63e07790067c06150a0d6ef780c5a54150a1e6ee780da0642db60bdb0f6d85f6c3e4e0ae70516aac0576023c0122826ec063f121e530f8e822748b25ab018b4a82f54b2718b018fc485a543ca61fc90432831942cca0d5f0664821bc150a8d01044285b7c2d4a680f0b6f63406110a0ce95a80c5a54191a17cd367e947f4c0a616df21c987bcc2d4a29c71f0395a942fb60a530b9d8381c160e0c673ccfad8042e5e0a5123059d60c2f4631390b11827cc1c0a0df306a898e836c030b7904bc82e643ca1e6018f4a934e4ba01c6018bff822fc1bfef200dd00c5ffc117e0dff0bdf83075e401ca018bdfa2806179a76eaf900c5a55580209d510d0821ec110a17db05ed8269cb38edc01b40c955e4145a4afed600d27fc110a44ff36ff8249414aa17cd6800828b4f7b28401a8cc914142fb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16555b9885fdc2fae17bf060ea8cc36e631f895d988372415ee0a77068ea1cc7b3a2fb3184b09f4d37663eb310f2b828754661eb318fc485a541a3aa3310be482b5c1baed9d10b5297e3b4663f1316498913fb06635f8f6ce87f4c6c0a6ad310f479f964163a8a00d698dc4c44089cd318516a34c6107a1e5342988270c1b860bc30be1b84c4137d8531e230b6744177db9318fff87dfc19fe0a7f4d6885afb92631e7f06bfb1183e2631fff0b2f82d7c19be8290f098c5a54a06e17cd5f1885a958c01be318b4ab70c4191e0ce93029947f41bfe0b830f79a98c4135e16857918698c681fa460b3ac18c4e413e61ff306f98202c2d160a9b0fe59640be4631f8904d7923cc2e4a47d705b7999f42fb6087b06539cee3b86316950584b6f4550621f9514828252c169672c706f98202c14560d9b0b8d837fc3de6e8316be8826bbd063739d3e6b6a0c62d2a0dff0f798230dafa209af052899df568220df304f98252c2ed60d1b04ad87c351fa208f9202763f4616dea5d146e896af3afa3303b373e895d42f76087b0f6d85f6c2d7676f4ede8c5a541baa1685054285f34135e0b6f0528903ade9420dff0461a1744cefa0df304f98252c2ed61f0d52e8953751ba3a8010bca93f75c6420c311fe29ce734ba370f927ee8c0db0ba31f951482a12851141d9d1841e8794c3ffe9ad106318358c16c617d30f6b8375c3dee0df7061787d7c1a7e16ff067f82214145a1695736882f542daa59390bed82d9c7ab5e6d18b4a85ffc2d4a7b7d0b47833a42f9a7102cd68c7ffd9c22e2d104d282e5c136ef4d1052f74b462d2a16a5492878b463ffedcd104eb827dc11bef4d1047f773463ffe94d1066b833dc1abe177f7a68c5a54dcb259c35148653463ffec65105b9821542caa1e5504aa8fa1412b60b5b06f98202c14560d9b0b8da03441b2e179706dba0a442cbd80d1eca8a0d4596a2af510f17a1d442d29af518b4ab6d452ea2a7510f9f85a95caa197518b4a82c452921a7518b4abed450ea316a5372f7ed462fae0bf7630076d462d2a16d5492885f5d2e81cb518b4a878c4182e16370fdb85fdd3d220de9205f820db06a3169504ea82b55caa2cd510b1b9b97c3c5dcd51eaa8878c4182e40bf7f0875546dcbe17d762a8795463f6e6e5f0f9f71546dcbe17cd05eb82fdc8afdd9518b4a87ffc16ae175705bb85ddc3d9e1fdf057f8230c2d4a16395148bb1842fb6087b6b2885a14150a16af04b785f3414a247d77050759463ffe32fb4028902fc3e1dc651d2488221418021f890fffb894414820bc90babb49442d2a16a50beb749462fae9251c26085a53c4a31fff6e48b3e4416ee17770f678597c3fbe1639514885f6c10f61ffb058382b9d3f22396729cc8230c65f629c7402887c3c2f9a0ce9777085a543ca61fff0be691f5c19d2605304b7a79857bc18051a4ce82e241b12706d223667e462d2a1fff0b5282bfb9f231f897948878c4139216370fdb85a55fd220d6905ea87d542daa0de9041b9814c2f9a50370bfb82e0c7c0e17db0ffd82c1c194e0ae774c8b93042e6e7467065c82c658b221edb0b53a1844833a08b7069b8259481fa36e2e2c8c2d1c12ce170d05299e1643e5a4592f4c8c26542f2a172505929df5ce5660ab70b9b836e48c160dd90f5c9ababfd2316950bfb87bcd3d2316950b52820f4c4b22b350bed8329c15ce239905ee8230c590a0b0d0b8688b5412ce08b9065c87b6c1b060dfd345c7ca470522c2910b4a9acf43daa8400d148c2f6d2e21c291fba085a5305231eb70f278367d88c1dc918b4a87ffc182e0d9705abbdd042d2a6e590b4aa5246d2ee16a505eb692462d2a0d0504ea837542eaa08d5056a85a543ffe16390b4282a150122af110f188285c3d6e840105bb602463ffe0b11060b8365c16ae691f05eb6bc463ffea711058b858dc3c9e84010f6765c463e8e09a7683069c4610021fdd0fffa0c44106a0c35051a858d418ae1fb706cf87f7c1a0208810f1e85cf43e5e17cd264960c475a220d370b9b85f35b2220ce966a06b4462f9ad911728882c2419d2aa614088ad703ca231f890f2987ffc14ca179773d08597bb2231f890f2987ffdfc22d111053285e5d4f42165ee888c7ffd822217573c0382bfb822395c14088db97c2fadfe118fc487ffc13921777311189ad42fedce118fff82735ac220a2d0bbb75847982208850fffb6844145a0a5ec308c20f4197221671842768463ffeaa110516823fb54231fff7908828b43d9df211d60882f5c3ffea211051687f7b44231fff7e08828b42efdfc118fffa7044145a0b76ce08c7ffd88c20afed608c7ffde821cc118fffb9045e8230a2d0bab6d04614a240eb3d499b53bc8231f890f2987ffdc02209a504328319414ca0d970f5b8793c1b3e165f06af8237c110ae7a0f008c28b42d2a1fff0bbf823fc16ae0b770f678297c3fbe2aed0442a4d841ad20bd50faa8335413aadbe1367e87c3ce6ee499cedf0d40dc3ffe08c339bb8a71c7c0e499d0bed87c3c3ff60e0705838319c15ceeee16f706f78618021fff04b795a9414a60c5378f085fbc984216a70f6d85bec197208b906ec82f643e3e0d4105cc85abc3d7240fd04b29bb4be3c31e532a7387b8c2d4e0a330f6d82c4c2df60cb928e1822e3bdc30c8d75709814bddc31fff04ca85e54164a17253beb87c7c2fde096f06ec9b12d71820a53062987b6c2d4e3daef570c30043ffe47d704b795a9414a60c533ccfa3d841a820b41767085fbca9ce1f992c6385a9bd9c31fff4c7087a54984216a70f6d85bec197208b905cc837642d5e1eb90f8f903f4dda598e1840087e243ffec66155b085abc1aca0b657db082e641be61f790b45836442ca20c310b18820a42e421ea91e5863d86107a09d105ec822e4120a16fb0b5185a0c3db66d76fdb0c594c3ca6095b0b6985acc8041ab61952a8355417560df304f98252ca1f993618fff9e01c16120ce955309b3f4a06e605305c19cdddd2c25399047382b9c2dce1edb0bed820ec2df609a731dc93ce4ed1640c723eb825bbd2c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe600fda4d424417c60c87365c8294bd693f5490b448221c190e0cf10f6d8376c3cee16a704738359cbf418349959aa95242fb60ca705739007c12ce1edb0b53b2dc3ea9375833202834dcd00e5091045b69526134ecb70e2a4c5c94164a08b72d6c82adbb2939e4904ab825dc159e0bdf0bef859fc12fe61eb76b864526107a1f27065387b6c2fb616a705b39f64c82099e49840085a55a4920981048b830dc3c9e0b4f06e7820bd80e21f4f463887fdcea621e2f0f798347538e2d9d105929a064bcf20c4ee924c5a543fba165372c4832f42cc61e63046985b5c2dee08df059f858f41aa6cd8906df82ffc3de6c44960c482a3b88930b090b4a858e42d4af78904e6bbe243dda6cd106f0833a4143a169534bb9d594150a16850bb7836bc6baa774f0b92ace23df13087f0bf69524d73626576fbc4c7f341bc20ce93668a1e2410fe17ed237761e263dda8b890b929a8141be609f304a599014a8218b89860f82874e209b3898b4587a2c13160df30bf98202c13e6176b05f582b2c2dd6161b04b5996db9b131ef5060eb67442c7209116ae082a3bcb1308010bc4a06241502089106cb8215c3eaeedf105c1b46242cae0bd7403885a53a3131ef52b0f85a542c2ec1898fe6920bb031316950fee8594db11208bd0f6187ddc1abe163f051e834f5e512088f06f4a2a243dea09ff0f7985c743d4a6b3705e685a54150a6b4cc544e51c43d7df2898584a8a243d7e09ff068ead703451316950f7a827fc3de616950fe6833a41bc22aed7c4488714fe8622e505ca8a0d4900e1685366882874d66df8898b4aa7c04b66dd889f84487adc1b3e0b9f30f5af1c43f3df0898b4aae0243deaea097284af425dbe2252505218346c2e361f1b307c837cc1016090b0b4582d2c1c16eb09045f8343c3de6171d06f49ecdc3f9a2ca527fc7ac27140216950f7987f342d2a830906f485c74d2ee0a850b429c933061316951652ac6c37a1316950fea8243c1bd21f3f307c87bcc2e3a697730118b0d4de9de509840085a543fba0b0930f587f54106a0c350f1ea3fc417061f3f0f7985a95c2120de16f04784262dda17f50f76b95441bbe65772a4977826586a0ce90406825ac1016098b0b18b182469ca17ed32bb9584dcaa1c6098b4a821443e5e0a1d266885a14869dea09840085e242d2a1e810498834c42f6eedf105fb82e0c4a4a1ef3068d837cc2d4a0c4b4a048287524a209cd110990c9ccaee72ceca04c5a543fae5ab906f4a4944139a7c4cdc04f20242f6e0c7705fb834758d61c809e80487f5413bee7b1045f74027c0121edf52d8780275b6216957ff887bcc3e7dfff1d6b8b6744d0320bdb0bed821ec4342ae80c7f8c7b7c3e7e16950f79828742d2a1fcd4df88243c1bd21ea529f79a5db37e31695067483784181a166b04b5837cc1016094b04c58df1493e21f2f0637832142d4a4cd121a77b7c618021fff43b8be7c412821e31060b858dc2eeebaf1053ba17c63f9a40cefcf8c7ffdede20917061b8793c169e0acf0f6782f3c185ec0710fa7b07c41a3a1e2ee0f8f67443c5e16950f79824443fee16a5340ca71c481ee67eafb78c20f43ffedaf106de8235c11ee1f7f5d78bebc6c3d609bedd78c7bd558e1daf18fffa0bc419fe0b5705bb8597c107e0a7f61789a14c3deabd711cb370bc7eae26852c178ed3c412ae09770bef835fde9e216ed66d887bd5fae1f4f1b0f5b118369e317895fb8879243d6e17b70f7b82fdc2d2a1ef3647885bb41a3a99b1063b723c7e1e2b6b1063b7c3c62d2a1ef50fe6a9d4581e259eb2a67703c62d2a1fd706f497d3b7ee3f7713749987ad5ee1ef718b6fb18035ee3083d51d885ef558e1f7718b76a9dc43daecdb1068e82f5b4ee3ab710f7ab1ec30ee30b1748d87edc63ca61fd304198235c11ee44fed5b8c30758761cb71841e9323c2fb6092705b3972945c36580d26109d23c3f79fd71edd882afb7ae3b9317438a61c33ae3c67177387b5c71ae20abed6b8c7ffc72da1fdec6b8c307588c1f5718fff8787415fdd5718b4a8794c3ffec97140b887f4c106608d7047b8257c3efe0de950b8725c63ca61fff06e987b5c3dee1f5f7738833fb42e30b1d227fad1c302e39e7104ab825dc18bef870cf38c2475b3a1ee71cb3882c75ace2f2716ce882f7df8e1d6718feaa89c32ce3170f0687933d5b3a1c671bc9ca9ec5c4e28a717538aa9c530e1ea7184888243b54e3a271267ab118314e3091106477c9c63f1217c90f0b82c75b3a1e271848885a3b44e30a57043b85cfd88e1fc7186bfbe1c378e30d9f5a5885b7b38e31ef5068ea0cc358e30c8d0be6b6ac318e30b1d0488b674368e30a2d0646a34c328e30b1d6ce8a1ac45cddc471f2e082c741a1df8718fff835dd31620a7ecc38c7ffce1ede8718fffae4c540e20925059287c7cd0320bdb3ebb979e340e32aed4198701c63dea6006c038c5a943c3a9ad1340c82f6cfaee5476d7d8c5a54107a1ef3068eb9ec42f7a87b11ead79ec77762b4b0d3d8c2444106dc7b1ae9c9a14b0f63d9d124c98259b77630d1d72e076ec63ffe0a7f5a5882dfb576355b90b4387a1c3db60ddb04b387a9c19ce4a78d1d8f970588c1c3b18fff85afc13be09bf055f829dc177ea5b0d6d8c3075df41cdb1ae9c8277c137e0abf04678595c110aa5b1f7d0be6c4143a0adefcd8c2215e361b9b19a10952e4434199b1840085e2412620d312d0396ae3e3630a1d65006c6c6141e0a853a63646c618021fff0b208790416220a1705cb85d5c19ae09d7044285f34191a4a236d586dac7b3a2169505169a065ee822ff8e358c28b5a5a186b185ed85f6c15ceee80ed58c7e253e6292b106e482bdc14ee6053041b82c750e6192b18f29a92c539621fd3056b826fc1a3a60536458672c799621e573029b82c39963d4b106bf82afd69630d1d6230752c7c962fb314298792c62ddafd30d258c5efcc0a6e0b15458879fc1afe98b18b8782c7588c1a8b1a67ab22c62d2af13143988323c1bd2fb316698782c63f1217c9056b8375c3c2e0b1d7d98a6b433e63) (ReplayFast.packedGroup 5 0xd570c434ec1a42d9ea2a8d834f81a42e9e0a2f7594781a61802afa904a087edc13eed6a942f8829dd4f62d9d0d7d4c7ffd7b52177f047f833fc2eae165f0fef820fdad521fff0442bb7c597520a435c98a61c42d7dcba98fffa4ea5726216bf6b54a61c3275316950f7a87f34694a5f4d05429f31b7b53c5a976d4a76a61a7efea8f6d4c20f5fd5217bd063185bfc110a61eb05dfa14c5ad52e270e2d4c315c19ae09d706ebbc6a4110a0b0944d4a75c43cad89a98fe6bc0a3e353bea90f0b6c6a63ffe0b11060b8345c16ae08d70f6bbfaa6110ad948df54c7ffdad520c570fdb85d3c17be1fdf051f834fdb951d6a98b4aa32a5d65286a90b5285fdb0d531f894d5485f2419aecca8cd54c794c3ffe92a9066187f4c3efe16950b52bbdc325539ca96154a8aa6110ad628e154c5a55b95216ff0b52aeca3b953088540c4672a63ffe177f053fb32a655dabb28c654c22143fba16530fffbaca5b15298a9066187b0c19ae0cf76594762a63cfed628cc54c7ffd11521777485485fdb11531fff505487dfc1bfe90a98b4a87bcd5651a0a98b4a8794c3ffebb29559487bcc15e608f3067f85d5c2cbe083f051982b9c2fb60bdb33e187ffd726268190b5f6eca63ffe0aff0bebbbdc3d65317cf326f6aca62f9ae328e594c357c2c7e16ff051e834f5e512177ef194c20f43ca61fff7b14836f4198609c306e182f0c2f861fd3041982b5c15ee1f7f7db8bb7c41706faf10f7a9c71c145ae129060085a5413aaab010bed82f6c13f61f47340c967d3c253c1292ec9af8c3825368190b6d82f6c3db617db0f93821ec2fba0bdd229c87e23ec53d6290674a18a3ac531fff06ab835dc14fe0d7f6ca4618a63ffeaa29052b821dc107e173f72c46a8a63ffea22906eb837dc2dfe0cff2ffaabec4177da229cfe487bd41bc2b02976f889494594a0a43068d85c6c3e360df304058242c2d160b4b0705828c42c6240d93ea7a17c43ffef0290bab8597cd18e5f4cf814d3d3dcb11b0298fee8594c3ffe1ec3066b833dc1abe0a3d069ea8a242efd9fc98fffbcf25cf92d7c940c485dfd066216beebe4c335d06621e56f3e4c2c95d7921fff0bab8597d72621f1f345585afbd7931f8972c482f258d621e56f9e4c30043f1216950fff87cc411620cb1055887b2413921777067b829dddbe26cfd6ce882e0c12c2d1c90b9282c958a9208b7055b85f6c145a914955d885cec3ff60e0741a485cdc13aa56cae8e4f9304e38e173755d8828b4156e0c8d28fea98c41a6eb6c93202b7324d40a31c575a46db262f1209f305f987fcc18160df30bf98202c1416168b062582eac15161ecb0b5582d2c3e560a3129419f9f48e8609a9060a888d4f9725d00ee64d901549921e77245c8349c164e1edb06ed8259c3d4e0ce72fd06932610021e53067897405f69208b704d8836c41b02ef4904a5837cc2d160a3106a89e444a4de17db0b7185b1c104e0ae704469a17bde9317892af882d242d160b51060a837ccd7822a55059582aac3f5a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xde10b07837a49f8dc369b6689bce5fad316ed372f9609c3dda582ef6b4c7bd42d2a0adf068e87bcc2d4a67c76ce8655a63ffe8c6942b49a6e4139d85698fffb65a493721756ecb4c7ffd92d21777050e85fdb92d3f1690f3fa8aa3e2d31fff50b4820fc3c7e173f7f54685a63ffeec696f348318dfd5208feef34c7ffde4d2177f067f82d5c2cbe1fdf0fff858e54cd2f5710b5f699a62d2a1fff0f7a8e59c2d4aca693473825bc160a8a68e534c341514d393a976f87c9a73b529269066fbfaa324d3c2690f7a82875b8d1c2698442b6524177e0d1d0bff771a62ffe51ff6ca47b1a63ffe1f7f050e837fb18d3083d58d4a21a41b7a0bbd066182b5c15ee0a3f0f7fb5aa4191e088530f5826fd14e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc2f7f54773a62f121fff7274878c412920a17051b82ddc11ee1ef77f54793a62d2a1fff4ab482694132e0b9704db8253c3d3e099f062f8297c3cbe095f0baf87d7ddad2179f056f87bcc110a169545b4894942d4a0d1b0f8d837cc1216168b06258382cd9a21fcd18e8bf5a4b05e0ce930e185c9415de0a1d05f19a8bb16d316950b5287f3586d2) (ReplayFast.packedGroup 0 0x1fff6e7485fa4162e16370b2787b3c179e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b103 : f 103 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 84, 90, 108, 113, 120, 144, 169, 207, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 207 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h77, h84, h90, h108, h113, h120, h144, h169, h207, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b45 b54 b56 b60 b72 b84 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
