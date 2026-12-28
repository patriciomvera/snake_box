import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,false,true),(59,true,true),(31,true,true),(37,true,true),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(59,true,true),(31,true,true),(37,true,true),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  (∀ z ∈ ([(53,true,true),(31,false,true),(59,true,true),(31,true,true),(37,true,true),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(53,true,false),(31,false,true),(59,true,true),(31,true,true),(37,true,true),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1



namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 62129722466349)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 22 ||| neg 38 ||| neg 54 ||| neg 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 38 ||| neg 54 ||| neg 56) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 38 ||| neg 54 ||| neg 56)) (b22 : f 22 = true) (b38 : f 38 = true) (b54 : f 54 = true) (b56 : f 56 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 77, 109, 113] := by
    by_contra hno
    have : (neg 22 ||| neg 38 ||| neg 54 ||| neg 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 45 : Nat) ||| 2 ^ 77 ||| 2 ^ 109 ||| 2 ^ 113).testBit k = false
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h45, h77, h109, h113]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b38 b54 b56


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346057)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 106113677910169) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 103915460010125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128106595147913))) (.fork (leaf 128107132035269) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 121510062301325)) (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158293))) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003799)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 123710025179345) (.fork (leaf 141302345490649) (leaf 141302345441489)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856913489)))) (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661971955796) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22c98490832e2799316650be182c8c4993169b06858a32618d608149864c7c94159120c9860585f2a7e931ec9054a8f0443cf527498ae9879ec16f609db051d87e5c2f2e36010b99830741765294984e98292c12960c0b0b858226c2f360b5b05918334c449317c30659858ca589309f105644d1262fb60bda9224cd804152938498b05828ac13b130498b24829942dca0ac905e482aca4f131dc318688257411a609fd055c896243c553589840589626181628889cc4c257413a616a30f878334c5762179b1344c302c10153a899d3882622551308d3052d85c2c189615889644c58cc10261e729244c76043de20ac89444c25741136179b0591833f411a5370984ae8274c72120b23067e8270c7a1308d30b1985e6c4a130c0b0b2d4e42613a6089b054d8302c1216165b042d858cc102608d29504c22a42d71320984e98202c3c160c0b04858226c2f36095b05918802611a63ff18fd9858ca5fe309d310f88302c2cb616330ac488fc610960c4b048585c2c15360a5b14f8c2c8c3f6608d290f8c5e2c2b113ef184a5858cc2e160b5a9378c582c3cb53af18fd282de413f132f198808284c19313cf19d588274a59e30a630b31879c249e309d30fd1883c42c6530f18609879ca41e316650be182c8c2d72089b1db8c302c3c552b71848582a6c46e31fc319384f5c612ba09d305258792c12960c0b048585c2c1136179b0f0d82d6c4e613a7191588770c44e1327185068228a44e3084b048582a6c1645347185258302c70e3089b05914a1c62c9209d30ee482f24102a16650b1987e8c15652bb1840087e843cc21d809ed8c257413a6080b0f0582c2c1816090b0b858226c2f36095b068d89cc275631fa31558c2c8c656317c30b1948ac612ba09d30bc58212c18960c0b048585c2c1436165b054d8296c4e630c3d05918334c2f8623318fd1858ca7a63090b0f0d4b4c6102a084b0485821aa72630c0b04858596c15363e609f18c35743cfa38309b18c20043b420c610ec04a8c61a1a0b6106518562458633751054d4d0c6187a0a6306694e0c62afa0bb29418c29643b7220318bec87d627fa309831f684bf4612221d809be8c57b410c60ab29de8c586414320ba499e8c5c2c2b1523d186ae82d6410060a589ae8c20043c161dcb1c308760263a3086b10e8c242c10b53ed1868689b425da30a1b061e4db4674820a589368cac8469423ca11968c2a2c2b160c0b0b858596c3d363e609c68c30f451a30c0b050d4c346164620d198c88216a7ea31613061e4bd4610c60cd29ba8c242c1095275185b08343410612b518b0587eaa66a3158f04898293a7aa3084b048587a2a6aa321510fcd495461816179a9ca8c5e6c52a30c0b0b554c546193621518b0582baa7ca30cc305d94b9463b9608589b28c5aec6122083b060e8c9463ece1e5c9128c5f6c2af61ec89628c5f6c18f5345186ae85ff417fa0cf29428c574c3cf60b7b04ed828ec3e8e1d670bcb82a543cba165d060e8f8425b231eb51ac8c2a6c4b23090b0f354e64612160a9b06514c64612160a9a90c8c79242ba6157b066385d9c3b2e24110f64859743b521e9d054a876cc2e653891866382a5251233111054a4c2463c9215d3065d85aec13b6083b0f3d8265c3ece1ec90b9987a742cb935118f5a821642ad6170b05e54c44611ca17329088c23cc15293e11847985cca5c231e490ae987a743b521733054a8265c782309db0fa34b0462fb617669a08c7a742e6524118bb38765c6c021e5c9808c35742dce0a970b5e8df8615a617fd0f694ef8610021d8119f0c3484106123e18b2485f243f920ab29af0c7e943c8a08849cf0c20042c921fe1040885f427dc3392104e94bb862e220ac89b70c786c1216095a9d70c79242ba61e7b047d8265c5cc12ce184ed8759a69c30c010eb38a30413b608e10b70881827ec31f330b994bd8612ba09d304058b58469412b6184ae8274c14962b2116b0c302c12862c8092b0c35743f7a167d0f694c5862cca0cb890b0c796c7cc321c11fd04b9863d9217331330c782419ca0ba89530c2004680216489130c20042f4239409630c7e94128a17049230c7adc7f413861868c8216250c31ddb0ec34c18613b620618f6d829027f43095d04e985c8c128629209dd0c7bcc2c652ba184ae8274c128631209ed0c274c154609b70447826bc19be0bff15908d28479420a8b0ac58302c2e16165b0f4d8e4827943080117908d702694309d304058782c1816090b044d8256c72412f218b24859847842222105644ac8613a60a4b04a58302c2e16089b05ad8e4864382292198e0858ca62431dc3061e484862c92175f05644b8862c921fff04af82b2274431e490fd4831a43d9122218b28820c278431e1106184b0863f8608a29a10c7eec18f609db0bed8265c2ece3fc19b00859725f830d5d042182e0c2d793bc184008d704100216491ee0c7f8410221fd09ae0cbb043b0125c18b248274c1192163298e0c7bcc194521c18b7985f0c11452ec1862885e84106126c18624829241a1232c18bb88290245831fc304a885c8c2fea24c1844d8302c11d528c186ae8759c2ece09db0bed87b6c19ce0c7b040385af414920b831d20835626a8316610f2a826d2728316610ec04a506181609ea98a0c26c42f1121418b058326a7c830c3d1720c76041a36170b05854e90618020d5d0ecc8200c14822c418ae082d626883178306ac4910613b617db0f6d831ec40830a410684831225f031d971b008c6024f030c01063d8201c5b020a490ae0829625b030c0105ed831ec1482090906244c6061576157b0bb3824c43c621e490b2e879742b520d290f644f20613b61eda9640c226c2e453481853e82962490317250b228205251030c0105ed831ec18920a49048489c0616e20a409d80c79242ff60c0704ed820ec3cf60a7b0f6485824189129018b328c4062f861eb89080c229417b13e0184cc829025c0316790f6c4d806600215d29300c300417b61e8705c3829043ef20b7105024d0063b020ac90f058242c3c9530018ef985fcc2e65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15db0ec3829043d8216c105024ad562dc608c305d948d562c3a3d55854a85d942e6535558531830f24aab161d0b994e5562dd6090b0bb54c55674520ca290aacedc418553e558bde82c6c2e360c0b0b058596c19362ab0912ac30041aba162305ed831ec100e0b8705f3829043fd20b7105ac88f4414b217890b218261410fa090496cac5db412da0cbe92cac7eec732b09db0bc34a65618023b010624829643f761fe9183049a5668420c489d4ac200412ba09d30f158286c187a2ba105a188b242d71289584ae8274c12860b229f8ac298c14992f15862c8242c3b95271591e885af2762b08010ac4876247d922e149e8ac296c2e160c4a9a8acb6441945251586058e4562f161d88948ac2d6447a22115862185af27c2b29410bcd4b85655921d809b0ac5e0c2d7926158b2e8e8562d3a1ec8950ac79242ba60b650bb287b242e660b7b051d85e5a502b080104ae8ef9412021f01066e8277440893be584ae8274c41ca22e519b28250c1686175d056e82c8c564a089b054d8302c1216084b0ac4876242b6235c49172c20042c92081106088580416023b1913c48811241cb080104ae87a541a020881046e87b74797133658b248e9c42b121d891c32856c43b6215c90ee48ec64564a1dc3144482c8c18160c9b054d8582c12160ccb1ae8877a45b49386584008274c664a31a512dc8f3242c662ec50fd189ae4168208c115e28b69614362ba112d2c2f64164629a590a0828aa634b08010b24825742dca08a514a48dc2464120ac91174822a413e215f10ec082b6419823b691494830f416463a29050d49c9615f20cd29d92c78843b012b259c628d8e2664b08010b2482574604a2949056487bc4115209f10af8883c4784a0c0b04058d7143b020b5d06608f5a2784b09d30bcd8a22411a60cd3065989ea2604b09d312dc8f3242c662ec50fd18d714578b0c0b0bd58a224102a0a651b944d7162c920a4b0f158286c15922ba105328a8225d8b0cd30bcd87e6c10b60c0b0b058242c14961f5b04358c124102938c584008257413a61f0104408c51412861fd305918226c15360c0b04858766c1096085b0ac48fb2411a53145840082574187a3a71050d8586c2b120c0b0b0582c8417e21df10f1085e6c12560b9b14808bb22408b080104ae8f8143d2a35851b1c855a43ad208af12fc8efe45e09358584008592412ba09d3054082044182208b706a4830f474e220f1050d8786c3b120c0b04858762c2f36095b0669858cc2f1a3e389782c200412ba363904b4875a46809330592028328a460b09d3066985e6c3f36250586058582c2cb61f5b0559858ca7c0b080104ae8f2e412d215690eb487d5c115e25f91dfc8d01665d224059c248326a700b15870ec38276c3bb61e7b04cb8231c744224489dfcc592413a616e50ee4832943b1231790bc5497e62c922cf9066985e6c14b60c0b0b858292c3c560c4b05648562414ca08a9045c4b3e62c9209d316bc876242f16084b06058242c14961e2b0b2d821ac15920a65065c8892410292d7984e989ae44f7216e51b3c8c5e618161e2b0b2d8cac4197136798b248274c2f16089b0ac48bee42c661e5b05ad8582c2e16092b04a5822e411520ac897dcc5f0c164537b985d985cca4f7309d312dc858cc2cca17c3040a832e476e217aa92dcc59242cb60b5b060585c2c2f56094b19ec4dae614ca0ac8935cc274c10c60cb30631880e43ce13cb984008592412ba09d3171c85a0410220c11045b83524187a3a7110788286c3c361d8906058242c3b16179b04ad8334c2c6608631f1cc318c3ce12e399a1c8d8e61002095d04e98760410163db106058250c70e134398400825742b2a163f06068f762407316490ec582e2c1816160b052587eac67b30ac90532820527bb33dc90b248274c4b3232591c6c8302c2f16089b0bcd85624438208d30b1982d6c2e16094b0564827c449b315f113d44e3662c9209d3052585b2c3c56165b0564858cc14ca17c310e082a6c2d36090b06858212c3b96085b06358562411a6081504548cbc42d720ad9062c4c9662c9209d319cc8302c2cb616330b32887041536169b04858342c10960c6b0ec487724102933998bc58266c3b120bb10ed88358a4b3309d304598328c1936160b05b5855d25d331649054d87a6c1216170b04258562c3b1215c906184d26610022f610ec04e2661002095d04ca856543f860951045189c6649820bf49d8cc257416ba175d0fae8237419ba3c2911588f6c42b121d891df48592417e21df11174877247fd20cd30bcd87e6c10b60c0b0b058242c2cb61f5b04358a1c27fd31fa31f548f3244f5208d29df4c20042c921d810408830441a922ee90b318298c49e21e710b2d8302c3b152ee986698216c12160a9b19744aba62ef21f849974c7f0c164522e9840082c043de237289a74c7b6c17b609db0bed8759c3b2e3fc09fb4c34943df12f698b31827a4655127699284858ca76d325a90fd18faa478d208d29eb4c592412ba25a90fd1876f445622ff11f548762411a615b11b9482994115209f10af88f1a64f5217c305918226c15360c0b048585b2c3c561dcb062c8cbc24f5309d30b1985c4c3cb6160b05cd4f6a618622da985b58582c2d1525a984008334c65520a5b04608c8a27d53179b042d8302c1216165b054d8f3c265530cd30bde87e6c2c16171a9a54c5c2c3d3524a98b248274c2e920a6505a88cbc42c652f2999e887a6a6e5316491eb882b2276531e0d1ae44aca62c160b6a9994c283446e2359104da4b4a63f860cb89a94c762c2f362cf106694a4a613a617c315d08f8a66dc216329714c78ac14362ba10b5c4e8a61816089a9514c296c6453170b062587622785308010b2487a041662173104648243c3e1e3a889fe4c89c43b112fc98400833043e821d891ea8830c26793095d0ade8f72619a62dc990688328a6b9309b512e4ce6443cd539c98ff485f02539315db0eed82eea43931ff904224fb263be236c89764c5c4c11a536c985f885c4a4d930a1b1d64c302c2f152ac98fd885ec41ac5) (ReplayFast.packedGroup 6 0x1d8111308cf843d692b0386ae8574c3b460ba304db8223c17fe177f05df859fc1a1a3d5d19ae87a7c2c121f850bc38276c3f76178905b88ed74183d24038f3c8cff4154609b70447826bc19be173f05ff82efc7fa21f6e99fec30041aba15d30b998e014132e1d9704ed85f6c3f7617fb0f0b87a1c2dce2ddd10be85c0c16b215c1060c85e242d7a16090fbe8c3f612ba09830541876fc137e082f0f6f87bbc157e0cbf068f830f4168a1e6304898286c4aa2175290bec200412ba227d0f4a826543dbe16ef06868ba7244fb164916de833243dae16d70b1b824dc168a1e6306868334c2f36085b06058242c2cb60a9b10e0891825b7b3b3d18de8243c3e1e3c3d0b3b4c6f613a62abd139e828cc2fde1d6f1eee821fa557b095d04e985a8c3d46176f0edf8354c1a1a179b042d8302c1216080b0f458ef024e7b3bdd116e4ecf61002164904ae825a416d21fb704e78333c145e0b450f318334c2f361f9b06058582c149608ab0564829c42bf13c3d8b248ef74119209770afb82fdc168a1e6306868334c6fbb179b1c988216a77bb21dd0bcf87bbc197e3ddd85a28f1725bbb0b710bc4858243ef2260117b68781243bb3ed106778217c14be0b450f31834347aba0cd2916ec7d3c3cde16770b37825bc1a1a3d5d19ae85ebc2c12178905b882ebc76bb0b450f318334a66bb094504898234a7abb179b062d8302c1a16080b050d825ac44c23c0c9f2ec5f8c60212e5d8f568b3d26cbb08e7051d85b1a74bb23d105ac8d6741471225d8f5482a5278bb16490f318334c2f361f9b042d8302c2c16090b0525834ac1156086b056482c9414e23af1040a4b67612261dcc9acec7ef42d79259d8b5a8adc43cd5299d86ae85ed43ffa0c749f4ec594415912e9d8b96825b42d6a15df04b582d143cc60d0b062d8334a693b0cbf045682afa713b1e490f6d82f6c13b617db0fdd8759c2af60a491d6687972663b0a491628890427a3b0c010bb6829241892165d0ee087c24185a17b49f0ec574c12e20a490fdd831ec13b617db04cb8331c46aa24109a0ec79242ba60bdb1a7485f6c153a157b0ecb890444aaa1ec89df6c200412c227cc99f6c234c2f360c0b069585aac3af21f049cf6c30043c9225cd052082dc45a9a0a490fdd821ec13b61ddb0f3d85a1c3b0e09170f6487de43c0a081d0b0e828145edb16190af14ddb6130626d093b6c592413a61fc519b6c27cc1029236d8bf88244c55112d6d840082e8414c21d809cb6c7eec18f6167b04ed85f6c14760ce704cb85d9c3d2e2f8c9936c20042c92080b05258d1b679ea1d809236c7c443bb1386d8632858ca50db1fc706138289c13b617db041d8339c132e17670b4b8be32475b09f1043285c125b5b0d0d0f6f4d6b614961e4b06058242c2b961e1b12c6831625d5b0c310588884324d5b17fb04038301c13b617db041d8265c2ece24110b4b8cb32515b1fc30f914c2b61516098b06058342c2cb60c6b1b9a82052565b08010ec0822641416160b0f654d4b62f9208149296c200414360d1b060585c2c15160b0b0618834443b013a2d84058782c645b0c0b04858226c585b095b195a4d0b61aba0c3b1166828ec3f061d830f7385af25f9b090d1eda4df362b860c3c93e6c21843b013bcd84058302c111533cd852582b22479b095d04e987a8c2b461f0492e6c79243db60bdb04ed85f6c3f76157b120882924759b1e290f644ab3652a21f049966ca0d42cb922cd8f6d82f6c69d209db0bed8225c3b2e28351208483361a5616ab0ebc85c126e9b1ec9054e89552769b1f7904ed85a1a669b2d8d040048d3617e21df10b8f4b5363c9224110f2e85f6c3ace0b670f438276c3bb61f790f3d85dec41aa1ec9047885ca2789b0a1b14c68302c176239149c26c2c441591284d84008257412d21d691d7a4be361aba0b6d0f2e85974506a338d8ec187e0c2d793d8d99da82aa25b1b080b1d4a876024b1b095d064189ed2531b1649050d8786c1816090b0bc58792c7e193a8d868d830f2551b0a1b0f0d8302c1216089b04ad8fb82491b095d04e98250c3e45308d8b2a826d2411b280d195a4fc36159215f10ac44dc3612f2166e9386c344414a21d809586c2004136a1eb51e0685954186a2e409286cad845ec2172317948f282421b083106188888418a2091115304e8362c922b6105648a3d444413c0d84ae826d43d6a0a55041a830f2501b095d0b418220c18793ff584008286c1a360c0b0b8582a2c161608310618831445fa135f58400825742ad21d690fa787f0c12a20ab904188f9d43c553af58f88830c465eb15d91cba85a2a79eb085105644b3d617ee09371368879ba71eb1fc30fd74a3d61516158b060585c2c2cb61e9b195a49dd614ea1ef49dbac30041aba17690fb4829627aeb0ac916bac7944106135758b99895d62c3a2a749cbac582c14552975860582a2c186121758fe88f9d618160a8a973ac5ca415223fb4933ac765c2fb616e6953ac567418b932758ae987b6c17b609db0bed87e5c3b2e37b8943ac20743b3a20758f46858b27f6b16230b9482644191927b58f41830f2776b0a410b0c83412676b160b0fa548ed63ca20ac89edac7c447b5217749adac763c129e0b4f048687c442eea1d6b05b58dad61816160b0b2d8326c656b3735065148ad62fb61d969e5ac265c2e652cb58b47855c4149230b51430821ea616b0c0106ae85da419d20a049b9ac274c2de63ba09d9ac302c19b52b358b8e82aa2666b1ef10ec048cd615321db89e9ac7f543b012d358bb9856726a6b17fb0ef38e4d62c860d58949ac2fe41709313584e9858cc10c62304971ac574c3cf60b7b04ed828ec3e8e1d670bcb82a542cba1ea51c1ac2a742e6528358ae987b4c2da61eb30eb985cca6fab0a950bfc82e1277ab0bd511b882a6c12161e6b16eac7e542d6935d5842d8234a4bab0a9b0485879ac17aa16b490eac292458a22f80976ac20642d7936d5851d87b9a4dab165b05ec8302c185532d58600879243db61e7b1a6ac290415221ec89c6ac28143c0a08190af1483561802))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2255048485e2271b7386b06514a36e18021e490f18824c43ea208d11a6a49d6e3e9e160d122d4ad6e18021e31049887c842d820a409aadc2d1418c617250f7c4a56e2c6617c318b04856e2ca208b918aa878aa6cb7089b06514996e18920a4905048782414821e2f0bb8822b4145d245b8fe18228c11360c9b06058582c3c560a2b169485b9413b12b9b86008d804132e1d9704ed85f6c3f760bdb1b4d8312414922a9b05048b26a6d370c6d0bb6825b459552a9b86008312414920a0913804b26e65823b3c9a4dc24944c35249b8b788e26e3c1216090f178826e2d9e335d04898e5441909271b8f248574c3d520ce5062487eec18f609db0bed8265c2ece311b8b998846e3fda0c5c9f0dccd7412262acd0bcd4986e2c92089b064d8302c2c160a4b051582b2416222e009c0dc35742ba60ca31db5825146dd616cf054c8582473d609db0bc382c5c188a157306018764a73d71fbb0bfd87d1c2f120a59040282a526dd7094513b585b3a75d708b704878a25410fe0a9b1b358242c2cc216551475c79ac136930eb84ae829341aa60a551fa84ddae76d60ca293b5c2a647ad53b6b854d8e1ac12160c131aea4f5ae575622550bed8581c190e0cc705dc8eeac15293e6b867e830f25cd72c8304004d9ae1002089b054d87a6c1816090b0b858202c3cd6158b1b814e1ae13a6089b054d8302c1216165b042d8bd442c653bab855287d6257570a090b4c83344175208790b7d820ec150d39ab8b2d8256c1816090b0b358782c6fc536ab844d82a6c1816090b0405879ac6fc53cab8f45820c259570c010ae982bcc2fe61615048a85c54112a1df30bce89f8c3cf221cb0adf8277c3b7e16370afb85e7c105e0bbf0f6f830bc2e6609970acb8765c13b61ddb0bed85fec19f60bdb052087f0414120ba90fc8833441142166f0b0687f0c6796170306ac4cf2e2c92349915b08228c15921e9b0f088a72e2e1631cb8ac587f42439708010600825742ba60a0d13a585a543d2a09950fe7878fc2e7e173304c18565c3b2e259d0eed85f6c7c260c6e93a5c260c10020c0104ae8574c7f161e690ab4875a42f9e0caf04d785ccc2b2e1d970eed85f6c19f60bdb05208282417521f91066887d3c46e21fc3044d8edc415713f8b84008574c5de616010f00859844616398b0ad787cfc2ffe390b0b994e62e7e1609970acb8276c3bb617fb067d8ca2c155e093f1c854ca2e6e262d9305a28251476ea2df31c8587e44123e160905d44fc2e2ba617330f21875fc52662d9304a28d0ca46170aa305ff85dfc5b2609451b694e42e180209970acb8765c13b61ddb0bed87aec3f760cfb05ed829041412178905d482bc43f220cd1047c89fcc14fe176f0b2a8cca24fe7095d04e98b7cc12860a331286875ba5be7371316c98251410623c530f458964456193ef385ea896725de708010600859242ba60d0d14b982044142208d7041b832dc136e0d370b998565c3b2e1ddb0bed833ec17b60a41050482ea419a216d705ea88dc43f86271894b9c20041802095d04e98574c50e62eb3055185a8c3d4615af0f9f85ffc1aa617331c5985e6a50e70c010ae9821dc2dee0d0f044787fdc17ee17330acb8765c3bb617db067d82f6c14820a0905d48334477aa16769759c2004180215d313998790c155e093f05ff8a2542e66089b1c59c765c181617db040582f6c3b021fc1052049cce6e262d9304a28db4c4c662e331499884cc3b9e376d04674a4ce2ebe376d05b7484ce2ba62f530b994b8ce2b3e376d0537498ce2ba634330b998265c13b617fb1dba8af4a68670d5d0ae98588c2e861f430b1e834f4153e0a9905dc8fd4c3e0d2bd386ae8574c2c46173304cb8bd4c13b6093d0b9e8247c2ff61de7054c8e4d26da70d5d0ae98588c3b460ba30f1e82cf43d3e3da10b0487dbc3f0a0a990bc38fd4e13b6353497a9c2004180215970ecb8776c2fb60cfb05ed829043f820a090ec082ea410161f9106688302c1516089b0fe88228c71ea0b1115304f14e2ba6167f0eef831fc2c5e085f04f78b3d4163e17330b048565c3b2e1ddb0bed833ec7426225496c9c30042ba62a130b3f8777c18fe162f042f85ccc430615970ecb8cd7411a61ddb0bed82c7c3fc60cfb0fc382f6c2c120c450520822841751371386008574c2efe1d7f0bef8297c125e17331bb68565c3b2e096f0eed85f6c7c270cfb05ed829044c270a091d09c334417512a1384ae8f57411a60cd30b098298c187a0a1b068d8302c2e16166b05858df8e44c22b0c93f1c30041aba15d305c085e043f02164116b18790c2e861f43065b8343c195e175f0f1f85ffc3afe0c7f0adf8260c1a1a1e791eae8cd746eda0a9f05b7858247ac61fef05b885e243f7609db0f8388d8e15320bb89eb1c2d1465052d638ae98900c50c6170304c187c0c177e17331c028265c3b2e09db0bed87eec2ff61e170f43835645bba0a99187e4a18e7f463ea30b3c8a28a7f47080104ae8574c3d2a09950b9f87b7c2e66380506868265c3b2e2e9d04ed85f6c694616ee9f51c574c3eae09af1d9e85ccc700a09970ecb8276c2fb634a38fdd8785c3d0e2ddc9451c200412ba09d31b1185a8c3d461eb70f87876fc16fe0d53068685e6c18b60c0b06858202c12d61d811130830d43d6936238ae98ac0c2e66380504cb8565c3b2e09db0eed85f6c3f761e170fc385c5c3d0e2ddd0bbc8fe0c6b8628950abf8327c153621d119ae4d70e100216491e618830c3fc20811069b858dc13ae0d0d19ae8216c12161e8b0fe84f30e2c9208c90ffb857dc3aee0d0d10c18cd724187164904e98d10c2f3e1eef055f832fc1a3e0b450f318cd742f361f9b042d8302c2c16090b05258596c3eb6086b056482c94102a0c650b198b10e2bda0ab29a21c3434570609ef0af7823bc7aba335c9fc1c35742c121f8505c28240c3b252b8385a28ca0c10be17bf10c18cd7411a60b1f0ff1858243f0921838bcd8216c1816090b050d8596c1536208c9941c20043cc60cd31641c5e6c10b60c5b06058242c1a16080b0f45825ac6e07) (ReplayFast.packedGroup 6 0x82e9657c300459ae1e2f1a0e85b84148130af86008574c2dc20a410f6d8576c17b609db0eed85f6c3e8e1d6705dd8221c2c0e1d971717823947ec22f4e9717c79242ba60a95059487694134a2ace9117ca0bc485e16791a17ceadc76ad242f8406859e476ad282f9267824342cf21e490ae98853c199e2cbb17a782a542c520b290ed28269414921fbb063d8276c2fb61dbb050387c1c132e17671567c7d642e66270f062e85dcc46c61f089267c7d1c198e09db0bed87b6c18f62b5697a7c274c2f4a0d650b678c23c2e0a0c0b0f558226c2f36160b04518234c3cb63ff090a7c574c2ae216a5052487eec18f609db0bed8265c198e338e9627c574c18921fbb063d8276c2fb616870bc38265c198e176716c785a94671f0a951647823947ec12d8f8f248574c199e1779165d8b23c182a0b290ed289c3c18ba17330f17875cc7dee1f850b674b23e152a17a506b285b3c511f31551847c274c2d56165b0f828dc3e142616329387c79242ba60b290ed288c3e706a0c5c9e87c79245f6e337706678b2ec79ee0c490fdd821ec18f609db0eed85f6c3cf616870bc382c5c148e0cc70bb387b242ef21f290fb28ecf4152a3df70f1785a7418ba1fed066c82e927bef09d30b668fbdc2d9e1f851fc187f8c2f663d089f7bc274c1226335d0bcd8302c2d56165b1c3687c1279ef0c010f2485bc446ae389b0f64879ec2af609db0bed87eec17b60a4915bd8290266ef0c010f248e9dc2de223571c4d87b243cf6157b04ed85f6c3f760bdb13808292274ef1e49062487eec18f609db0bed879ec198e1ec90f9487d94152a349b06514bede3c920b4504a28333c2d9e0a9913c083594760217db0abd8581c190e0cc70f6482a542c12283106688a652756f1e49063685db412da1f9d05ce878bc145e3cd7149b82d14128a0ccf0b6782a641aca2d371cf58276c3cf6381b0f644b4de3c9223570b048894444a929379db58228c3d862cd7131b8dd9c199d26378f248574c45ae1ec90f3d825ec2af61d7b05bd8276c3bb617db041d828ec3e8e0bbb04438595c3c0e1797054a8bb5c154a1ea5129387d642e661f0905dc8761419e52ed7860082a54154a1f590fdc82284177122d78fb28e06a79af28d71bb54b35e2f4a0d651f0d85b3a71af2cbb1ebd4a35e168a0ccf0b528bc9a7eaf09b10ab88333c168a39da9dabc24347aad2b5786008965c1891235784848ab1a7aaf1e490ae98d49c2d923f970b968973478ae1fbb063d8276c2fb609970663890446c0233e69e2bc300418920a490eb8825c4145e0a4104568fc9a7f2f0c011c4b8d804132e1d9704ed85f6c3f760bdb1d4b8ba5c4b2f0a4904b8855c414820ccf05a28e71a5d2f0c6d0bb6825b4592d3a978bc4831243ae20c6d0bb68b25e145e1e2f141d820ba712f1e490ae98b59c199e0b45165d8a45c738e3e17062487eec18f609db0bed8265c198e33e712084a45e7bce2ae71e0b8f85e12da3d7b05178331c3cc617db14ed831ec62813c178600879242ba625cd0624829043f760c7b04b88276c2fb6331d04cb8331c67cf0b290b0e8a2427bcf0c010ae9831b4683a0a4104b882924663a1fbb1a108587413b60a9d1e5a4ab9e18021e491bb3897341482097105248cc743f760b2904ed8f8743b761f089bb3c25b4145e1e63066987e6c2c1608ab1fb44b59e2ae216a517938c69c48ce16f1153382a54198e17db063d88cec14912a678bd2835942d9e39ed0b82831b4747524678ae98949c2f1217db0fdd821ec3ef60cc70ecb8276c3bb60a950b43823941aca17330fbc8587441aa172898d3c574c738e17890fdd831ec13b617db0b338265c198e1767054a823942e66161d052e8797418da159c9f93c34243c5d2f2784a285b3c1aca0a95066385f6c18f628810bb68ab6a6a4f3e271fe34949e18020bdb063d8290416e217889f13c30043c92360104cb8765c2f2e09db0bed828ec3f760bdb05bd87b243e522b9b0b968996a7f8f260710c38c31c538e0ccf1d9e82d1412da21910bed831ec189239c786848f31a538f3ec704b68b31c145d3ec790c885f6c18f6288106248ab1e2d9e0d0904a28f31e718e1e2e9663c31b43c5e2c3b06514e31e2de20909104d4c31e18023387063685db412da1e2f05178ecf4448e0a4105b88991c2fb617bb063d85e247c8e22550f844f91e3c921f6504d48e06a4c8f1e490ae9855ec198e20469123c79242ba61edb05ed8276c2fb61f470abd8811e3b2e1ec90fb28e06c3d3a3b87854a87a942e6533878600886442fb60bdb063d8290414920b710bb88ecf2430f0c0106ae85cb4432217db05ed831ec184e16e70624829244e0e0a410bb887704145e1ead0417831d4533a21149383c30043c920a090b50834243d921e2f0f3d822b4155a09db0517820bc3ace17b505a6879724c0f0c010f2487ca43d921e7b04bd855ec13b61ddb0bed87aec3f7617fb0fa387f1c3ace0bbb05ed8e3ec2e5a0c490524879744df616a10684878bc115a0aad0517820bc169a17b4937dc300414821771051787ab4115a082f0f1782c247a3938fb86008e2ec199e0b45165d8feec14823d7b05248adee136217711ced828ba7af709d30636825b43c5e0a2f0f318edac19a608a30bcd87e6c1816160b0b558596c115616330f7c829cc3f6609250f8282a541aca16ce9fddc300417023ebb04b6828bc15e21e630bc48334c2de209090bcd85b3c181608650b5585c127d770c4916c085bc41a1216cf0f178219466ba39510b824b2ee18c6355b10ed8334a71770c01199d825142d9e0a99052c835943fd239eb04848290266772d3b119dc25b444760a2e969dc300418920a49144085bc416e216cf0520821941a1217051d1dc78bc2d56255119ae488ee18da376b0f174b0ee76d615e5130d490ee2c660bc304514a0ee3c92360104cb8765c2f2e09db0bed828ec3f760b7b06868976c3d921f291b4d4976e55b6376a9cedc798c53b70cd30afc8876e3f36160b04554bb6e18020aa10f90821e275b71f210edc4ab6e168a0945066785b3c2ae2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb850ff185bc411a60a5b0b858312c2b1215a1052c8a3fc1ab163618b248596c3cb60b5b06058582c2e16179b0f558252c11a60ac90ff19040292c3164904e983594834246610b675f98618164ea0af30c5a942cf26260a730c302c2f3608d30509919862c661e5b05ad8582c2e161eab04a593302c4c30c010b248274cad4227b90fa790e842c6647810b2d8796c16b615a106058582c2e1617ab0bcd87aac129608d3056487f8c102a23ad0bd285b3c152a307f054c87d1c17d21fe92e1050e862c9241a1054a87d1c13b61edb0bc390c8418160a4b3e6082b242d9e1e65054c89dfc9e4141a1a55083594181616cf2750c5e6c142608d2ab50c274c2dca6d21295092a8418167d20a550d40045ffe1f4ea950c2a543e8e09db0f6d8281c3e0e178721908302c611e2fff0b6787d3c15324f21042d8242c15360cd90fac82ee43d860b22a790c300411a61fe30609831143c5e16f10b848bfc4148215a10ff48c1fa864309d33e90c226c2f3629f0b690c30042c9209d30b1991e042cb61e5b05ad856841816160b0b8585e6c12561eab04a58234c15920cd90ff188eb42d9e27a9169487d3c59ae0a99183f82a543fd21f472e10c276c3db60a070f8385e1c14821f591d6d83112b04309d30ee987ccc59760ccf0b52822942c920d5d0ae9859e4c58216cf2d609410418160a4b0ed582b24cd8208150bd282994152a1f4f0fa382a6413b60a070f838339c132e17333f6082fa410321f590b5e8208c17717ec1983f85684c3020cd30bd18218c8d8166c19c2487eaa8d830d050678828bab58315d30ac38e01413b617651e5a58b06f98242c1860594102f9831649052585aac998323ad05645d3062cf270c0aa60c574c198e1d971e6f82a52b1831e87042385de42f0970c184e99a104f08243410b729cd0418164e410b1982d6c158a1ec50b8585b3c199e094b32a05cd0613a6165b3f20858ca8683464104e9858cc9c820c0b372083194cc8165418b2485b94164a308f05648302c13e2178b0bcd89c943d117e41a7208302cdc83308f3320539062f3608d3050999906158a16cea320c59242cb61e5b05ad8302c2c16170b0f9587aac12960ac50f6285b3c199e23ad3220c5be43b620ac8bc20cb2ec3d8a0cceb420d9e04c08148418b998339415295041861582762c083090d13ff501063c921f470b638276c14761e7b047389852cf0337ff2e4051e0613a616330b2d8796c16b60c0b0b0585c2c2f16179b0f558252c19a6750104695560613a60a4b04a58302c2e16089b0bcd82d6c401208a2b0c0c592410b60a5b15148242c2e1609b104358312c102a15890bd2832a4152a380504b287d1c140a0b051da657206c902160d19829d20613a60cb31ee4592062c921e493480824942dca5901040697c0418160a4b280098c02be0316490f248274c1136179b04518234c3f66163305ad85c2c129621ff3180c2a543e8e09db0f3d87b243e5230c8ba80c592467321589056488eb449b15901860695802d2035e0104869b802e2031fb90edc8580c1845410191d68fffc2d9d5e0184068cc12dc0333050b7282294ac0316490f248274c1a4a1f2506518333c11360a9b06058242c1496165b18478216c159216330b678234c3e520c1306b287b245c6a1e2ea800c5e941aca308f0b674fffe1532178497ffc97fc13a537ff8b06883fa4fff2bff0fa74effe11b229fe95ffc274c660a08a506518226c181625ff8f158596c52b529ff9d1f8357263ff165b0b19487fe3c9215d30bd287d9411ca0d650f6485b3c16f60a3b0bcb85ccc3e66288e9c7fce8a4114528ff853e8c3fe2ffa16bc907fcc4fc105e0b6114264ddfe502a1f4e93bfcc74410293b7f8f24835742ba60aa505f48c1fc3eca08e506b287b243cf6157b05bd8276c2fb60a3b0bfd8561c3d0e16e70bcb88f443ef217330b5e85b8c2c09307f86ae82a54700a1f4706638276c2fb6168706738201c14b223d105ac82a642d7a1f79043e85812437f16490bcd8a8a418161db119e64eafe1816160b0bd582eac12ca0814965fc35743cf6097b0abd8276c3bb617db0bfd8221c3f0e1e870b73829642ef217e90bec85e142d7a0c0305dc4e4fe1816293f8545820c2627f086d0b368fe7a7c7f0d5d040385b9c5229263f908a82d62747f0be91d2e4a8fe3cc6087114ed488fe13a60a4b04a58302c2e16179b05ad8334c11a6086311ef4bf7e18f209790fa785834443e3f5e99efc33cc2e6523df8609858ca7bbf349f15af8f89c2cf2160d166f4a77e2ba61fbb063d8276c2fb608fb04cb8331c17520a950f4e8f37e2b4a1732966fca37c12f23f5f110f87d3a51bf275b1a938eadc7a1d3f5f8b248c87c15921f25130d8328a56bf1e490ad0879e4181a15e105f088c7c3db615db05ed87f6c13b61ddb0bed820ec3e8e0b270eb387e1c2e2e157b0ecb8261c3d923601124d88cec6f3d3f9f8f178ddac145d379f8ae98588c593e21911afa87d94152a0c8d134f831742d3a1e9d0f1785ccc3e661ea50bbc8f7da4d3f15d30ed985fb42e660a2f0bd98e36a593f09791afa4d27e3c9216c904e48c47c112a360104cb8765c13b617db0fdd82f6c6a3e231f860085b8411c20a409a8fcad5c3f3a16791dab89d6a623f3c1f063c858342c9209790fa78887c1592321f98aa8292a443f0a6510ad4f07e503e1f4f053c89d6a483f1d971c0fc95544821281f9dd789bbc6fde090d0b3c8b13a6fdf0c6d04b6878bc145e2cd71fab85e2418f617db066382a542d4a0ccf165d859e47af6080d1dab49bbe3cf22b6f063685db43c5e082f166b82834180216e10470829043db609db0fa38e35c152a16a506674adbe1802346f0b708238414821edb0aed82f6c3fb609db0eed85f6c10761fbb0fa38759c3f0e1d9704c387e242ae22d8e9a37c3004101a22af1bd782904683a27af166b878ba6f5f0ce11e5749ebe7d5e1e489dd7c30043c9216f111ab888bc17121e79185782034595e22af05208fabe3db60bdb04ed85f6c3e8e24111957c2ca4152922af8f708f2be1a1a) (ReplayFast.packedGroup 6 0x17270ecb85ccc153a0c8d134a5c926cbe2095ca924c257419460a9b04858216c11a61efd3b048d452a89308010b24901243fc20811045b9c12290937eb106695c12651ea1fd0a824c85d414356049ac589c3c28093080104ae8274c9312094305a185c8c11360c9b054d8302c2c16090b0405828ac3cd6226104da87ad43faa1d810fa082b042bb1658984008d9ac3e820c30acc4c30f462aa0a1aa4c4d5a24e911718996ea8200412ba0cb50b108760412824c893b44c298c2f7956899130859843c16366b04858b0b2d513166b0f35994241816090b0b2d82a6cb0615c8984059f4243c154c898bea830f2e913080104ae827cc194635151ae48226c19360a9b06058582c1216080b050d828ac10b64709061e879547a694709840082574146a1efd0ec08234c3e820ac10af282f62fa130c0b04858226c12b67108ba84c242c12b66790b284c59ac3cd60c0b04858596c153671099b9a8228aa213318110ea85f6c3ae20bdb063d9784493a1760984ae827ccfbe20b5d1ac48efb487e274811b2d8302c149617cb0f159d02419fa4c0996e48234ae81308010b248257411460c9b054d8582c12160ccb0515879ac10b608d3066987bf413fa0c630b5a835043b021de9041098fc44202595106488dae2c7e31eb92ca850fc672125750bef8c257413a658b138788774cb3e265f1861e91e4471fe0a1aacf8ccf241002095d04e98328c6412089b064d82a6c77da0c0b0b058242c2d9617cb0f15828ac3cd6085b0b5a8234c19a616210fd9876f43b021e4112d29e3c449521f251b945e3c62eb215d8ac78c59243ffe082905f65c3c613a616331b2d8302cae220cd310688c7029ee31e490ff687a9418ba331d054a82d94aa621ec8a5b8cc604e6e32c51062454dc614560bd8b1b8c2f0cd4e1437184ae8274c187a1dfd05298204c2c660ab30f3a82fd2f2e30c0106ae829243f76087b063d8276c3bb617db0f6d8339c2c760a470663829042d7a0a951de885f02d4e358b10b19529c6100209b53e3887d0452ea0a1abe38c200412ba09b50f5a8d5043e820c3d061882bf4b0e3158b1a548228a90e351b10b308d96c1816095d04e98286c876209b50f35825ac12160d0b054d8316c114608d3066987ecc19fa5710a1d8c200412ba33c90fa0830f418621e8b0ac58242c2e161e6b0f4d87ad415fa08a2a8d8cd9ac194561b18462825142b1d7eb18bcd8216cdd630c0b04858596c15367830b358c570c114546b18bc29d9443b255ab184ae8274cb16216330689952c4187a161b0b0587b2c3d5674b1844c82a12a963085506518d7242cc2366aac58cc5542cb568b18600835742ba6162305208bb6c15421f210ba1876e43eb215a50b9985dccb6617b318b1196cc6ba620c5cb598c79241aba16230f4e856a4a9821f593880574c62fda0c8cb698c7ee4177208a10568554c62ba616233d1882634153a270f1fda85ccc2e520c8d0ac8823d4159a0ae30f718edd4ac630d5d3318c5af48c631e1911e85e8c618020d5d046687d342afa5c310b948270411ea15d4ae18c574c136616a50ef15d0c618021ebb0bfd8b10415e178318451960c613a60bc31490520c6dca22190b818c34242b395031860082f6c18f60c4905248282465814fd1856985b4c10fa17e2b3e8cbf0416b147d1860085b0415e217ed0ec852f463c92090706838276c3bb61e7b043d8231c3d92225d0624557463c920a290694829243cba2c11063d5274656b60c48b8e8c200412ba09f306518226c19360a9b06058582c1216080b0be58286c19960a2b0f358216cb2a20cd30469876f4e9a26cd18f4a826542d6974d1840082574187a1efd0b098d4543fee0d371df68250472120c630ef45fd4612ba33050651876f471a2089aaba8d1e44114567518fca92d44baa20ca312ea855fa96a3095d04e985a8c3d461f5304f98b722baa309f31c6d5b5461002095d04b4875a4141a09f304c18cc12b2a308010b2482f6413b21fe10bac585463eb21f07060b9c402bca317e305695b9462fb608071dba5d9462ba608e50ab9875cc1772165d167087c1a94a30a7f0b36876faa4a3084f0b368313a84a315df0b3687b7ab8a3095d32288334c11a616631fa85914612ba0a830f81830f2b0a3509105db5a1463cc61752a428c5fec76e9705184008a8a42b1221bf0bd88ccd2bf231ddb042b5be463ace1e5ca7c8c304c1426171eabc8c7694f7c1679185e1858ca8f23095d04e99b6442c66165b04ad8302c1216179b0f0d8f9ac11a56d9184ae8274c13861fb3061e98a4411a5799184f682acab32309d30f158596c2c6617c30b3285ae2832317e90b5e5fa4613a60a1b0b2d954429d2308010b2482cc43e6209f8a348c334c43b609f8ad48c300416b20d590f608f802a5233e5504e958a464aa20a1aa148c2574143609e9061e5b2462c9209d3061282de2a9230c630efc5924612ba0c4b113885c2c19fa0a5b04695c24647e209d2a848c20042c920b310b9887a22be231d770662825da9e231d7904425dc462d3a374cab88c257413a60a1b0b2d96842b62308010bcd8296c1816170b0b658312c11320a210590856229a23166314ed5d4463d8a0976aa88da8442c6565119670879ea8a23095d0fd18f9ac1645691185d6821b4197d71118ae98265c14ae33dea088cd0742d3a34e8af08c5aec6122083b0ff68c942ac23085b048582a6c3cf22894ad08c8cc418796a1184ae8334c11a616630409830f284231db10b7c5f0461002164904ae8274c3cd215690eb482da43eae1fb70be7822bc19ba09dd3a60827248fc20ac50f6285b3c199e7cc1165d939828fc358212df05ef862c3a0bb2adf0c274cbcc20ccf0b3c9cb8492c262e1049287694134a65e10b1990b042cb565e18ae985ecc2e6615970ecb82e5c3bb617db041d8221c142e1e070fac99b842d9e7e613e6059b861aba1623054c9630417720c0306115cb863e9e0d2513dc58b861aba09d324b082a543e8e0cc704ed85f6c2d0e178706738201c2ef263610b1990c8418167cc10b6782a64b182)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbf050d85c6ce6f371890f5a54de6b312095cb1bcc25742eda0c6d2a249e5e4157d4d7984ae87ffc3efe0c6d0f3f9e5e62c265988acbcc79242ba61fff293c833b415da0b2f0fbf831742ece17db063d83124fbb21f1f05848a2043cfe1def05a29f9a2a4f30c0106ae9dee43ed20ce9323c9f7643d9d747985648219449016479b7dc82c24e0f2092eac3cc5ccc132e09db24285c1e6fcd20b4505678edd4ff733b010b528b2d2df730c4912ca82112ef73095d06ae8274c3ffe7bd90f9b97a64fbb2089f385c831243f760c7b053d8276c2fb6083b0f6d879ec2f0e0ce704cb8331c180e68b9395c87df419fa08130b5e8228c2c66089b064d8302c2c160d2b045582de4c2b14ab985119c442e5731e4906ae87ffc82d2793905a287b2417de0b650fc283114152a0bf90acc898fad1731fff259c87afae1731e490fff858241612097f0b099f9a4168a0bef144085f6c2af60cc70ecb9e4e43d914b398f24831243f760c7b04ed85f6c3cf6178704cb8331ce4721ec93d1c9e4e612ba09d30ae987ffc187a4169050d82d1418160bef044d85a9411460a950fd985d94d1317a3984ae833f43dfa650921cc5c8e61002095d05b283114152a091904928328c11360c9b054d8302c2c16090b04758286c3e361f5b0f35830f419fa1efd29249be642d6a1eb50ec08208486e17bd984ae97764b3116bd98bed8331c3b2e3d54a9ecd51241a3d63d98ae9878cc4ae97dd984a29bfa2bbb3095d0fbe833f41146089b064d8302c2c160d2b04558784ca3b171d9860c82902a3b30b792a2497b6283b30c01266c87922bdb30d5d04e98584c102616330f999e964dab24ad93aac8312295b30c010f2494364c9b2171f04848582414824cd98ae0825c444a23e3eb26cc30048d320d090abd829042fb670d98ae08f8faa1b31e490ae987b6c17b609db0bed87d1c3ace157b0ecb85ccca6b2171f054e87824759a0c5ca9acc79242c1217650f64858a415296d5986ae82924eab31fbb053d8276c10761edb06738301cc2b216bcb8acc2a74126a0b2cb0acc300418860b5906ac82ba4183208191aad82904133208eebd2cc30042ba60d1f055f82c2418921fbb04ed85e1c3b8e09a704cb85ccc153a17650596831143d421734b42cc5f6c17b62b5ab82cc574c198e17670ecb82a547c220c5cb7ccc200412ba0cfd0f7e994242d6a0d410f5a56e6614926b99a34c831229733177105b885f8aa7332fc10b6958e6644c24a70a1ccc7ffc3e6e1ebf113087ad29b330d5d0fdd859ec13b60a3b067387a5cd551699986ae87b6c187609db051d8225c3dce6aa8af4cc257416165c890b85833f4751966998b049c0628d330c010f2483424d0316a998600879242ba6611905869fc6414820a09068487b243c521629062e82a54f13308f30ace5626642220c5cb44ccfd842c6548998b3d9cc6414761d830f4b85b4afe331e490ae9829241892177104b887b243d5209a9054a8317496331db3048e5cc661aba1fbb0b3d8276c14760ce70f4b85af43f0616d2aa8cc29443fe9651984ae8596c12b60c0b04858226c3c363e6b0451584663c92396d3fd45f8661aba1edb061d8276c147608970f738ce342da57a198f868be02b4330a9723548760c2da572198fd287ae2a4330c010f248265c3b2e179704ed85f6c14761fbb05ed82dec14920c49340cc29043c12701984b887b22a0331ff104328833280331e490f3d8e85475c16fe98f09905a29fd31e490f6d82f6c13b617db0fdd855ec14920c490eb8878243d9163e98400859843d6a09b50afa87d042fa175e98400859243ffe17310f98821dc181e160f06878223c3c02170105a4932a42bee40e933b48291495d216c50ebb905a43c264c08a574c257498124169067e827f41146089b054d8302c121616ab04258216cca5217050ebb8331412ee43f106318334a81d3086d0b3685db43fee0bf705db823146ed56769b7348d804132e1d9704ed85f6c3f7649690624935a482d2456936b4dfac411a54d6984a282d143aee288104bb515a63c2616130ebb82c243fed496985db8231482d264913354505a68a5209d2bf34c584c18266048b734c2574c55208a3044d82a6c3d360c0b048585c2c11d60c1b050d8596c1916084b042d8562c187a4fa92b548222411a61f4504a287d843aee70a90418541a63ec260698f88830c280d30d0905205fea6149224110f14886429f53095d04e987bf4ad5208130b1987ccc2c261fff0ffb832743fea1f9104a8859dcf35217db063d8312416121e130ebb5e6a63c9215d30abd82bec198e17670ecb85ccc11ca0a9d133082a544e1e1ec8ab54c2edccd5308c52c2851aa61aba16e7054b9aaa62d7a4aa98b69821f415a552a984ed8339ac5530ca304ae8226c18160a1b1be6532a6116a5928ba54c3574100e16e7054b974a45f8216bd0b4985b4ae1531f9104a895ca42ced40a98b4287b9419095f298596831249e5309a73b94c276c3f75572986b282a644f0217db0b038321c198e1db9054a87d64134a3b011418574a61aba67d117e0875f43da55529960883172ca531ee52c28514a6c0921dd33924564a612ba0ca3044d8326c15360c0b0b058242c14360ccb05158216c187a522905228234c19a643f10f098318cbe215229b3a4857943e8a0b450ef487c4417b14c2984ae82d743d7a15d106518226c19360c0b0b0582bac2e36085506ae8fc5417ee096d0fb89f724149217b30fdd829ecae2209db041d85ef419ce0c07057489c52fb9315d304b687dc451025cc905245572613a66749302485ecc3ba6724919e49fac411a60cd306098284c14c616630ffb875dc6b920bf704bb82eb42ba615d105b082edc16121f71144083124b99317db0fdd821ec14f6157b0fbd8331c2e4e17670ecb8276c3bb6083b0b998229c19ce09fb04e387a9c122e0c0727b859d2612ba09d305ae90fc43ba61f3304ae8574c2c460ca32ea882a6c17ee090b042d8234c19a61efd0f098584c18c635150ebb87fdc12ee0bad0b3a8574416c20bb705848a2042fb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5dd58fff85ecc2eca08e530248227c2ade1e130b8c8cfb2d3ab15d30472835942e661f790f5987812fdab67650406859e41002095d256a87a542b2a099f0b1f82cfce8a94ad5a5a89dd542c9209d30fe28289416be48d5382c8b72419a617a33fca833bc1a0a0ae91982523562ba6161d0b9985d945b920a1f06698234c3c267f50bbaac20042c92095d04e99c55412860d43045b8243c512a089b0f4d8302c2e16080b0525823ac2b160ac90f2887f4417ea083106889da52e2ab095d0ae99d9542c3a17330bd99812416ba6514bb2ac5ca4e0b216110f999fd9467926a558fff8328c1936160b3f5882dac10360cd30bba8298c17d974558ae9921542c3a081d0b998577c2f665d50a42ac5ca42c2250558651875d480ab2b29064d5fe5612ba0d5d0bd18798c2cc6085f05668328c7c62089b0b5e8302c3efa2ed0a9cac257413a60a1b0b2d8336c59120c3ca6cac7ffc3dfe15ff0b078257c187e59958b3c9a6565b925194a4cac318c2cc67f64a8cac334c11a6166330525fa56136209710ab8875c4ad2976958b1087602ad2b080104ae9cc54b62a0b45338a93254ba2a1e950eca8577cf92b1e632e4ac334c6aa20a4ca64ac257413a616a304d18568c14fe0cd30fcd8216c2c16090b045582bac153609f90526831343bca0975065159c5610fe1e632b088334ab62b081f0bf785bbcba29731584008257412d20b691fab828baba2b160d288a92854f22a1679328add7a4c14a6d68bc8ac79e4922a166324245245613de0a632424544562fca094505a2833bc11de2d810bed8331c152a0d65230ac2ebcf42b09512d0aca3d4d42b1f110fe8528562c9209d30fe28309410be0cef0f3191a42d82b0abb05838331c2c620c390adc82a52f02b164904e99f7941146089b06058292c2cb60cdb0564996942c654fe584e98331c2ece7059054a831743e6617a5068e9f794a7cb08a3365290f964ed2089abef2d8dc413a55de586008574c14921fbb043d831ec13b61ddb0bed87b6c3c760a070b338265c2ef60cc70bb382364152a08e50adc826e42e66161d31ec85ca43d220a41049a83424134142e58f24858a4134a0a490fac87eec13b60a06b272d076415e144e586218d852f1cb094505a294f6451021eeeb872c574c2ece1d971a0883172fecb43f120b457d963e120c48b7b2c300412120aa10bdc82b92cecb15d30fdd831ec684209db0bed823cc132e381eb1b2c79242c520b29198e575962c46173b0f838251c182e0ad105728308c2f7159658f24999942fb670590f14820741492087b0b3d8776c147609170f4b97942cccb0c7b068b82a5c14927c2505695299615921e510fe8549963c9264650bed831ec18921ea904d482a546cba0c5cb232c7924198e1767054a876a418b948658f8889692e0cb29cb0f4d541963c922e1129d285f6c18f65031062487aa4152a08c70b638776c14761fa704738247418b953a58ae98331c3b2e4840bed2c79248d524d990bed829243c527058b2d2c7994c54945a584cb914942b2d59a58f248225c152e1e9704ed85f6c14761edb0f3d8599c2ece167b0524831243c527aa5a34c8a9d2b54b08a33284972246cd652a591308c232c54b089d0f3950a9612c67990be52c300415421f08b652c228c3ce63b35044d552962c920ca3044d8326c1816160b052587d6c58860ac8b052c35742ba61fff0ff185714ca324845045e82af416660cb704ff97a64b84a7dd9054f54c963c920c490fdd8276c3cf608a704d387b243d1a169d04965149613b61ddb0eb38799c54e949258600879243e8e08c706638276c3bb617db0f6d879ec122e0c7b054b8292418920ad325cc8290414121ec90ab89f0963ae217e2ae12d611488496c25862487eec13b616870bc38aba2884b095d22629a714182a59890f24825743ffe0cfd0f7e8584c102608a30ebf8226c16120c0b0624823ac18361fbb04ed879ec11f616870bc387e142ef216a50f6487ca42d3a0c9d05d487e443fe969c58f2482574a6f20cfd04fe8584c11461d7f044d82c2418160c490525878ac3f760c7b04ed85f6c3cf60cc7054a85e9416ca0d650f6482dbc13921eb90b2888482898b080106008592412ba09d30b0a82454a6f20cfd04fe8584c102608a30ebf858cc11360c9b054d82c241816160b04858312414961e2b0665828ac3eb6085b0fdd821ec13b61ddb0f6d85a1c2f0e1d87062287e142ef208f904529f1143dca0a530fa282a6413320b6f052087ae42c821d810ef48354417b223e105645f11618025d510669831fc2f461f710682826643fd20a40ac22c5db4931215bea422dafe42c2a09152c0297e12808b0a49264283122bf0b1e490ae997a64bb0a0aed0b76935e4fbb21f1f29bc8584c3cfe0b09062493ca412597d859130830c2bb0b0c0106ae87ffcc30a1f69067487cbc6c0215973eec8776c3d9e1f870bc258616820a74851b008265c3b2e179704ed85f6c14761fbb05ed82dec14920c49234c93214f9096285954d855c43d917c85beec94de42c26171ea642d84143c91748584ae87ffcfbb2089f2cc4830041aba09d30ae987ffc3efa16130409825fc2c660b090f99831243f76087b04ed8776c3db616870bc38229c134e0ce704cb8761c3f0a0c450b5e85ccc2ef20973049682cb43d1a1ea104f187dc477696105b34c8b602820b095d29bc833f43dfa161304519942411360c9b06058582c1436171b2e0285db418da0abf069b92622b80b1fff0f9b825fc14da1fad0f5f9cde43f7d78058fc882ea2b00b0d5d0ae987ffc174609b70eff9f7643d3e77f90bb692624177d77f9a9bc8584c2efe0b090624896543f096bf984ae835742ba61fff3a7c82e8c1a6609b70eff9b3e4b31216490f248257419fa09fd04518226c18160a4b0f159f7642c261e9f0bbf82c2418921fbb04ed879ec2f0e1f850bd282d941aca1ec90fb7827243d720b5105645b3e62eda544905df5d3e6b2f21fff2f4c98de43e6e095d0fff94de419fa1efd0b098228cca12097f044d8326c14da1fad06058582c3d7e) (ReplayFast.packedGroup 6 0xb731c4858c761aba1fff051e87c4c924a16d3054a8760c3d7e1f2d0fdf875c414921fbb295492832a23b1e490f1498032823b0c010b1183234164e1f2704ed820ec3db616670fb382904e0620c5ca50ecc5441945721d8ae985cccf4da1d97313685f6c5b016c1dbefa9bfb4e259741d84b8829242cf60a3b0f4b9a072b03b083b2cd65a07612e20a490fdd829ec13b6083b06738301cf7e96fed8600923b417020971052487eec10f60c7b0b3d8276c3bb617db051d85cec2cce0ce704cb85dec10ae0abb066385c9c2ece1e97054a99d94c5da1e490ae9878cc965a1f1304729c16491320d29050e96bb413a21630ad76c588c19196aed8400859243fc20a1131da58bb61aba15d30b99858742e5232d532769e3b42d7964ed85b189584176578edb1ec82a4c91323fb4a476c574ce95a4f6d0f1992cb43e2659650ab8980329edb61ad3db6981b2aedb176306719e9b28edb1e511ec65edb62ba67d6d16c082c242fb609670bb38765c6ae97d6db1369e9b42c3a796ca6b6c2c74d949756d9bf083572aadb0a41062e8b3843db5796dbf368342469c20b832cd683174107615670ace5f9b618020a413736c7b6c187609db051d85fec112e522cbd36c574cc21a17330eb88265cee520a48b136c574c2ae20a490fdd821ec13b61ddb0b438265c3b0e1f790b9987d8c3c09486d86008290453921f08b036c30042ba60c490fdd831ec2cf609db0bed828ec3db608a704d38599c132e17670f4b829042e66161d062e85674152645ad056985d8c3d1945ad854982cd41a5959ad860087f6c180e0a410ecc83562c35b0d5d0b5e9883419ce0ae70b7387b9c2c3a09db0eed85f6c14761fbb0eb38799c2af60c3b05249ea9418915cad84ae8777475d609beba56c3574147a4b2d310682d8c2c3a70ad2cd282b4ae15b7e8d12b082ecc64ea1f97042b8315c13b61ddb0bed879ec162e087b20229863414914b2d8f248574c3c667da505b9875cc152a0cc70b6385f6c14760c7b0473829243c520c5cb496c201c2dce484cb896c7ffc3dfe15ff0f9b8583c2e5e095f061f859e4e45a0a952316c7d1c198e09db0bed8339cd099722d8bd2988b2a45b1ee73dfa588b618021e490fff9803412e215710f14875c417de1fbf32668339c15ce16e70f738276c3bb617db051d87eec3c2e089706a385c5c2af60c3b0624829042de246990fe08242412fe089f0b22858341aba15d324e6828f4f39a0b7325545e736c21a1f9305b19ca32939b15d32b6687f8c16e61f93308682b943efa1f33049c94932ad9b09d30ae987ffc15a616d30bf1878cc3e660ae5049c87e6414861ebf2d528e6ac2c6609c32d58593362ba6160d2786878cc3e66738d0fbe9b534819960cdb7dc82b92819b2fc1060085b4c112e16970f4b8276c10760a3b0f6d876ec3cf60c070b3d8290418920909234c9f2941ab16d4d860087ffc3fc6169305498227c2c8a5e4d052087b6c2bb609db0eed87eec17765f64af26c7f04d09a17db05a382b941272524d0624829ec2cf6083b051d99fd2a49b16f104e99c134e89a090b054d8256c4875744d84e5826ace961644d8b2487a2c3c964a64ac26d013413a5684d840392136152e7bf4b826c274cbf1a2d6d2026c782cea125c88afc6c20042c923a2d0ec085ba418b235ad0ee582b2412161e511e555ce361aba16bd05b19ca34fd1a256105d98c9d43f2e0857062b8276c3bb617db0f3d82c5c10f62d8130c6c31248d321f92bf46c3004112e1e9704ed828ec3db60b170b3d8290418920d09048487e4ae51b0c0106ae87ffc8d524d9934cc82b4c2fb60c49052085a5c18ae0d090b50820ec7c620bb304bf8289c3f7a1fb506518daac3d7d4f0d8600835742ba61fff308687dcc16e64a0d3d06831243d7e7e19052082a842d42590d0b5e87e0c2da61697041d8301c1ab1590d8ec185b4c1606089704ed8579ac21b0d5d0ae985cccc41a09970ecb828f413b617db0f0b8f972f41b1fff047289b442add4a0d8b3d98fd414761e96b106c30042ba6173304cb8565c3b2e09db0eed85f6c3f76171705ed8b6048d520c49203487e4ac01b0a492006c7eec14f6167b04ed820ec14760ce733fac301c3d2e7bf586ae8bf04ba5216d306ac8240c2d7963f58ae982dcca7317df58400830041aba1fff3f4a829243f76087b063d829ec13b61ddb0bed820ec3db61e3b0b9d8281c2d0e08a704d38599c19ce0997049d85dec13f60d070ec38271c3d4e0917042b8331c2e4e1767060382a542f4a66350bf285794128a0b4538ba87bfc2bfe1f370b0785cbc12be0c3f044f82fbc1aca156f06069a5d415d208190ff485af4148215990fe08356469321783065187afc193674890b0587904a6e16975852c87a1414097175b3b28203412ba09d30ae982514168a55b50b9483174e0b216110479941d4c4ea16a30f518b7241aa5627584ae9f8d4fb6a1ddd04878327c2fde544906b29bed4137e64b5046c9e86453fe0b90a83ac592413a60a253fdac328c534a1dd8b7dac30041aba170d04c88ad543da2159d052085af41a120999059a82682c76b0ca3202a82dd2fb6b080104ae9c6d43d2a1595282a556d62ba6161d040e85ccc2eca1f791c6a823bae36b0c010ae985ca418ba70590b08823cc3e6653353f9a95124c96a0a41288a972d43e1a53d904cc9f79414b20ae912d2572d6172254b529ec8359477fd54b5aef28a7fac96b0c0106ae82e043d8270b5148a87bbae16b20d50fbc87a1414b140b58f1a834b2fe6b08010b2483574166208b13af4825dc3aee1ebd2d4885af42f064c290afb54cd618020d5d0b8682c3413220af5288a85674aa620a412bc885b8c1a121e8d0b5e82cd41a5a15930ebb94f62fc6b080104ae825a42ad21d69146b89d6acc6b080104ae87ffce86a09690ab4875a416d21f570fdb8273c2e5e08af0f578f77ae86b1fff3f6a87bfc2bfe160f04af830fc2cf2160d0ae987ffc9b2a0bef2eea85ccc3e667f6519e490f54d3aa1e1d0f59855bc3f7e0d05053182ba4a52143d58b9485844d4a9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5018be31c574c2e66099d049687a343c3a5d82b231c574c3ffe1fe305b985ccc3e6679a304b894e8c3d1a47a30f1a82e4c181a781506b2829e42add47a384ce878b2f7470c010f6088f4414b2158505c954e8e1aba1e1d2ec1833542d7a1e3521115368e132e521904ed834248b471fbb06245e68e18020d5d0b119fc8c18921fbb043d831ec14f609db0eed85f6c10761edb0f1d8251c114e09a70b3387a9c2e4e0a270520824d4133a1e2d0f46875c43c3a5d830b5e8564c2ffa0903057287ed410ea09a10fa882d5415197f2386008342416120a410f6d8576c13b61ddb0bfd8351c2e2e0ae53d0182e4aa6470c010fcb8215c13b61ddb0f6d821ec408175238b0e9f08cd2460c49043d97e44a2456923860083424145a556ca891c30041aba1fbb043d829ecceca09db0eed820ec161a1edb04e38289c1482093539fe85af43baa42238bfe87ed2f8470d5d0eb88292410f60a7b0eed820ec3d4e085706039a08ebb0648238b5e85ff412060d58b011c30042ba61fff2841831243f76087b063d829ec13b61ddb0bed820ec3db61e3b0b9d8281c3e0e168704a38589c134e1667060b8265c2ef609fb0ec38271c1a4e1ea7042b82aec2e4e0c070513829042e661f3328619330c2c3a4643045a824d4a07a158d0eb8876b42e5217eb0b088242ca9854cc38fff857fca68554c384e999d94101a5343061987adc3e1e1e7932265430e12ba09d30fff8250c3dfe6765232182034116a09350691940f41536158d048585fac3b5953438fff9a50c12be6765232182034116a0935281e856343cf21dad1cc885faad2870d5d0fff9960c8c861ebf0f5687efc3ae21e1d2ec185af4166a099d05965190e18020d5d0b1185874ceca64430b94875c4a07a0b35065085af42c623e3125be83232c8870c010f24835742c460a2926c187d649706503d059a832843d4216bd061185ee415ca6fb90bbc85b8c1766097d068252e0ebb0656310f7182b34176616f50aea5760e7c620ae305665360e2c4615910b4883232cb071fff045a824d4a07a0b2d0ac6875c43c3a1dad0b9482fac2fd60c0b04858596c153609d30b199120c3ffe0d653141855bc14f25482b141c3574aba273fd0f8685af43da20b9904d05520e3ffe2fb90ab75120eb1060ae4bc41c23542d79588386ae82674e7fa7a030b5e5420e18021e4906ae8574c3ffe0d09058482904a4321edb0aed82f6c9fd2173304ed8776c2fb61f330fdd87bec2ff61ec70fe38759c2fce1e170fcb8351c14920ae50ab8878a4145278030fdf87ab43d7e7a030b5e8310c16b2097d0ebe82ecaf4071e991a205680e13a6540305a985e6c10b60c0b04858596ceefa0a9b0b19831cc1145540384e98284cca321632bc01c317448220d1d061682034f3fa0b0d2efe5000e12ba09d30b5187a8c16a54ffd84008257413a609950aca8267c2c7e0b3f33c8877d2e7fb0d5d1f1887ed410fa1fbd2bc8577f6ebfa3e3126fec310c3f6975fd86ae85af43baa17830fda5e7f6befa76fd377e987f4e3fb15df0f5687b7ac3fb7efd0b3c99bf2fdfb0a2f0f56820baddfb0a7f0f56876faedfb085f0f5685e7acdfb0d5d04e99fdf42d7a0be32bc88328c11360c9b06058582c2cb6777d0b8d858cc89fa3e512318513f62c46411d0b619b05415d260fd04aa9da22c1fb0b1f050993f92fefb1ebd27be57df6137e1ead043f53df662aa777d84ae8274c1436165b061e858cc13865394a5bec230c4ee9737d86ae8574c837a0b730b5e87af4aaf96d7d860087d1c48820cc6aabec30042ba6447d062487eec18f609db0bed87b6c114e09a7066385d9c14820a950472823cc125a0b2d0f46824d4e4fa081d062e5c9f63ffe1eff0aff87cdc2c1e172f04af830fc2ade1ebf323ec29e47da1447d86008792412ba1fff068482c2414821edb27f48276c997a1fbb0fa38759c185a0a49054a855c43c5208e5062e855bc3dfe15ff0b978257c187e1fbf05f78227c14f20b450f3187f0c2c1a7eb1045182d4c11361e131c68506f618021e490fff87a4cc17a4cbd059a878d414821edb04ed87eec3ace0a490624878a4185a0c5d2e5ec7efc3d5a1ebea65ec30042ba6503d04ed87eec3e8e0c49054a8342411e6523d0520582f6180215d30eb893fa414920a410fdd831ec1a120b3504ed85f6c134e0cc7108882cb2a67b0c0106ae8574c3ffe6fed0f7f857fc3e6e160f0b978257c187e16793a0e94474bbba7bdd321e9d0f43c6608930b6982b4c10fa16bd249287ff4152a08f3291e829041a125f28a91ec576c3fb64fe90eed820ec2b4e0aa7103a5d0f6e43a77dd29cc590f6180208970f4b8276c14761edb0b3d88102a07b0c010f6d8229c134e0a410f46834241a5977dd86ae82a4cfd1a565d0b5e5ef7619ce16e70f738276c2fb60a3b0fdd855ec18765b98aeeec7ffc12fe4f9d390e87ccce6ba1f7d3b6e85a5c3d2e083b051d859ec14921d710fdf87cb43d7e1d832cd65db763ffe756d2bb687d8c3f7e0bef0f9687afc3b0616d30ff185a4c113e16453a6e9607414f574dd862485bc490da1fc10b06820043f3259ad041d85d1c158e0a950bd282b941272744d2c268242c3b021e8b0f25991345c421e4116ba5cd7618020d5d0fff91974acba16bd067382b9c3dce09db0eed828ec3f761717061d8292418920a410eb8824243f7e1f930f9685b4c14861ebeab2ec2d8ce15a0ad2a32ec30041aba1fff044b8325c2d2e7e8d04ed8776c10764d9934cc8339c10ae0a27052483124148216bd1f18875c42d420b630fdf82ecc3e5a1fbd0fda87afa9f3b0c0106ae8574c3ffe1e332b4e8225c152e16970f4b8276c2fb6083b051d87b6c19ce0cc70603859ec14820a95052483124154216a105b987dcc3ae21fbf0f9687afcb21a16bd0fc183562ad3b631d0600835742ba61fff2d8e82924189215710eb887efc3e5a1ebf204e87e0c2da61ed305b98324c2afa0a9524368331c2d4217db061387ed2813b0d5d0ae985af419ce09db0fa38785c152a17e305b982b4ab63b15d3063d936642fb6) (ReplayFast.packedGroup 6 0x1ed30abe875f43dea17c10fda831d414820a8d0650858c2ab971fff33a589c3c3dfe15ff0f9b8583c2e5e095f061f82fbc3d7e167906869952c3ffe08530f5687efc14ea727d0b249632c51b678cb0f618228cb912089b0f4d889841816170b05259132e2b163d74bc65db4c4180158cb8600835742c46168d0446858c43ea20a410f6a82b343dea17c104be8778ace971fff04c69e52c3dfe15ff0f9b8583c2e5e095f061f825fc17de1ebf0b3c83434155a654b85a294924c091794b8ae998d9418ba080d0eb99c62c93165e8b0b3c820042c926a4b32258320415020cc90f5b951242c6d6a4b8400825743d2a083d04cf858fc167e0bdf0f6f85bbc7de60b4538e85912ecb167f8b0bbb8273c16be08df042f833bc2f3e0b4515095fe2ed7164f8b36a8820ba9f175b8b2024826fc3dde478b96e482d14a3295b8b848798e2ad7170a7f0edf8207c168a6750b1c5c57dc12ee0b452ae45762e1002095d04b4855a43ad2275ab2c5c78bc157e0a5f05bf87fdca891498ba7e883572e3177bf53f715462ed83a533d399995a2c96e55e8bbb4582afc3d5a17bebb45c2ab46939568bb80595dcc9ee66df32285878bc17be0a5f05bf858342cf21e493445878a414921fbb063d8276c2fb6099706639102ad11715d32e859e02c152a1f47066385b1c13b617db051d876ec3cf61f070b33831ec11ce40450624831743e12159d0bb98bb6c8ee55d0b8ae98265c8b4a09db0fa38759cb131450b84568217c14fe16790b0687924c8167a0b0f14829243f760c7b04ed85f6c132e0cc7327982a52f41770590bed831ec149209710ab88b60413de0b1f0b228244cb0160c633f5882d4ac8171f332c055102e152a780b8bd299fcab01709d33c0a8304cd4e1700b8eb88207414921fbb063d8276c2fb616670bb398f64e0b167f3b27982924189209710ab8875c4aee64f732179921b43f8275f336f9c24dc115a0d36baf9c574c8ee608e50b9987cccfde608ad058f8244cf02951f3843a85ed418fa1dd4bf79c5efc2e3e15ef0f3182514b406080104aa8e8b419461d81064d857a42c16171b3b4450bce2ba62d810bb285f6c2e6609670bb398f62c9e715d30fdd831ec13b617db0b3385d9cc7b21733382c82394103a477327b9c55fc115a087eabb9c2fdc115a1ff6a3b9dadcc115a7a1504b75adcef42a1e6ea5b9c30042c921e4906ae8574c3ffe1eff0aff87cdc2c1e172f04af830fc12fe0aad045687afc3f7e1d71052487eec10f60c7b04ed8776c2fb61edb0b438229c19ce09970b1d87a9c122e0857066382634152a17a5060698ecc14821641066a859e43e9a0ccd0694878742f4617c10b99875f411ca17650ef1855bc113e08f915b08d264128a0913056482c64a032255105a958ece3f8216790b248357413a615d30fff92acc2eca090906b285ccc2ade1f330f0e9760c56c208cd0b5e82b243dc60b990bbc962c4df7216330ff185f0c3e3a51e2a559c592413a61fff044f8251412265b330bd9823942ade2b611a4c82b241812089106518226c19360c0b0b05834ac2d56165b051582a14110a1633108085c6485221d78ad99c574c2e661f333c0a5ccce18021fff0b669ef749b464a93068482c24e9a64ed3054a85e94cc661eff0aff87cdc2c1e172f04af830fcec660a41216993fa4b97976338b3c830348fa566338ae99bf4c12e20a49043d831ec3bb617db0bbd87a9c2ece6033221985874103a173305b99c34a88670c010b948317413820a2d0fe687d34e1a560338ae99d14cb5260b730b995bf4e2ba6737d301185ccc2c3a6922a3e9c574c12e20a490fdd821ec14f609db0eed820ec128e0b170bbd8301cf3a60ae505b99eb4ce8a579d38ae987ffc11ca17333d699d64c3d7e7ba30f5685ca43c3a1fbea769c331cdafa17db04b8831ec14917ad38bd290b4c2c820ca3044d8302c64da5a14a169c574ce6fa53230b999e68cc04574d3859385c9c13b617db0f6d879ec18f6469905245c34e7bce0b0d30a98574c2c46173330118587412e20a490fdd821ec18f60a7b04ed8776c2fb6083b0b4385dec3fce0917042b85d9c144e1f790b94831743d2220d506169cff42d860be305d95854e2ba61e3304729cdf412e20a490fdd831ec14f609db0bed820ec2bf608a704d39c164180e28750f1a856d42f320d58a629ce26418dd74538ae99d64c3c6608e539be8590412e20a49063d85f6ce4fa6765382c820343dda081d3b7e97df4ddfa61e3053c9abb4fdfa71fd04008b9742bee1f111d068d26410427048a6c9c318c156575938ae987ffc2e66602304b88292410f60c7b053d8776c2fb6083b0bbd87a9c10ae1727060396a4c3d7e78e30f5687efab52767650b0e8b9d2952715d30b11831243f76087b063d829ec13b61ddb0bed820ec2e760a070f8385a1c128e08a704d38599c162e177b04e387a9c122e0857066385c9c2ece0c07051382a542f4a5ee333b282034b02679130b999808c2c3a09710b94826441522611306465e44e2ba61e3304799c164125a081d0f465844e18020d5d0ae985cccc046161d05c0825c415a2172904e087a443d821f593c09834b4e7fa1fb50f4685af4159a080305fe87b8c2f72177930665e04e2b6a0b58ac09c30041aba15d30b1187f8c16e617330f998587418ba0d1d0be6820b487c609710b9482644152209c1064687ed4e7fa30fea1f1dd48c1aba7ee33b7e97df4ddfa482306ae828f417260d6530f1829e43f8651e3a9f28274ac3c71e6f0f56859bafdc71d713d1857b8e1aba15d30fff87bfc2bfe1f370b0785cbc12be0c3f2fb187afc3d5a1fbf0eb89d38c16e617330f0e9a08ae9c71fff3c7182394c8fa156ebc71c30041aba15d30b999808c3c3a17292ec187b044e295f63845a9918caec6737d301155d8e2ba6164104b892d8c165a08f304ce52d8e10020d5d04e98574c3ffe1e350b5e87af4f8c617b3047285d9411e6156f044f824b414f209450f46856343b5a0beb0ff58302c2e16080b05258596c669a0a5b0ec08b8842c661e130b8c82d4c18c6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f713583940c49a0e17db0ed98591c17496b078f2487b243cf6097b04ed8776c188e1d670f3399eea9a0f1e4904d4954a4a06165078f2482a942b4a72fb0bb89501cfc0e1ec9281885f6ce1c97e078600835743cf6157b0ebd8276c2fb6083b0fe385a9c3c2e0bdb065385b9c1482098d0b509dbac3f6a174d043e8778aa80f0c010f248574c3b3a0b4d36fd87b243cf6097b0abd82dec13b61ddb0bed828ec3f8e0a170b8b8595c17b62d810bcb829042e6616a1237d87ed419e634510bc95b7ee18020d5d0b0482824a0620a410bed87b6c2bb616170f2b9530413b61ddb0fe385c5c8df60cf30bc98780c68a21fb4a37dc35742c460a231a288280c3f6972fb8600879241aba16232dbd9746c2f4e1fa704338319c13b61ddb0bed820ec3cf60a070ee38209c2b760b3b0b838205c3d9208d9057891f44141215c10ee09b9eab6f70c010f24835742c46667b04d482824e1ca0c5d0bed8759c16ce0bdb0be38309c13b61ddb05208281c1a0e1fe70b60857043b8208d9373dc58e415860a3d0fde9386accf71e490f64879ec13b61ebb3272529ee3c9215d325dd87b243cf6097b0abd8276c3bb617db062385e9c3ace1e6733dd9adcc8ee65d1b062e856742f661e3305d28a204973660491c3599ac2cf7715d30fb882e943c661fed153a52eee3c9209a90504956eca0621f710bed8591c2ece211b05d2556eec3762a9b0f5287b6c17b609db0bed85e9ca3775d1b3872586ee180266bb062e8759c2ece09db0bed87b6cf17566bb8ae9876ccba360ba50533828ec3c8d72bb860087924b1760a950fa38331c13b617db0f6d879ec3d920a093c5ddc364148158bb8f248574c2f4a1ea90f64879ec12f6157b05bd8276c3bb617db051d87aec2f4e1d6706a38799c2f2e723b062e87bb4a7365a3b291d87fb43ee21733150a85ecc13e6632b249d82294b835493bae0d8328c11360c9b06058582c1a5616ab0fad82acc12a60c63062993c4411dd5a3b8b248274c3f8a5eeab91dde2642ba5523b8ae9824743c660ae5144099392d8771e490fdd821ec18f60a7b04ed8776c2fb6083b0f6d85cec3cf608fb050387c1c2d0e17870ee38229c134e0ce7060b82c5c132e0a570b1d824ec1a0e1d87052387a9c3f4e09e7048b8331c2ece0c07051387b243e5254db04c6859e4adb60a95293287d943dda7cdb2a2d827ccd5d956db849283054c5b65d1b062e83474d662432b3e6d9516ac5b7489b2e6d9f36e13e65d8aae6dc20042c92545b06089bbaaa9b70c0106ae8574c3c12169d062e9296ccd361fed138d85ccc8032655b1309829042ee20cd531ad85af4f2e23bd10bc89f56c10fa0b58a9adc264cd849635b9a28878d43f697d5b86ae85af4f2e20a19041c8310c2ef9655b86008357411b216d105c09c564126a1d910f498264c3c5a16bd0fbc87934129a164d0fda829f43f7a09050b1c82e9294b715d30f4694c94ba36091d0f1682a543c661e353a2dc2d941725545b84c6859e4bd36505b2c2dc7d94d6620a95382dd746c18b9505b8b248274cd5366d9b054a9499416ca1eed29cd9bc6c3fca15e525cd9ae6e144a4eeaa5cdc2514f42a17aea9cdc257413a60d4304f99766e3e2263b4b6cdc257413a60c152e8d83174e1ca0d1d0f4e87a942ef23f8325959bc6c168a0945047757a6e91366a9b334d8249483d67a9ab34dd41943fda5264bd4dc2494182a4a9ab54dc27cc98a54a9b8b248257413a6789b04a1875bc2e462b6104a887a6c1592170b0b888c72af1376f1b0ff29b46ad1371fc319e55226e2ba61f6535988984c152a0c5d0ed999c6ade375aeb04928305483d65b1ab38dc3004148217712c8d56c6e13e66d1b2e8d83174e1ca6b310f9987a94f6d55d1ba58c8574ada3715d3268dd506cd8361733387285ecc3dda761aac8dc3354199a7e1b0ef182a94180a17910be05f86e1aba0a3d043e9386e3e6a1fb4bb0dc3574b8360ca3044d8326c1816160b0fad82acc2f465711066687df4f1055c1bb5388274ad83715d304d9876cc1199541b86008574c3ee217710bbc8290414127deb05d2878cc3e661db31fc1831741a3a6b3125f58274cb16216330632859942f5d4beb84e9962c42c664f913ef29b292fbd70c010b1185694a98229df387287a7419a20ca1045082d343f6a0b851a2885e4c957141eb8b248274cbdd70a253775c27cc9dd71f113fda5dbae1aba0cd505da82354f5d759ad0b5e56bae3c9215d3283282a54a4ca1f330bd282d943b52271b0fb287acc3ef270eb042f8297c143e09f3045691daae1d7736b23b98781413e616493fb295604922a0ac928ca82c944efd476b96e48cd72f6d747733fb28cf245ed24914b9b5c35748ee609f33fb287af42d7a3a411a20535ae3c9216c904e4827cc8cd5456b8f24858a41652092930b5525ae1aba1fbd04be82d62c2d70a49043d831ec3bb617db0bbd85d9c4e1e1728b335c89845ae9466b8f248574ca3160925060a858a4165216a50ed2824a485ca0a490fdd821ec18f60a7b0b3d8276c3bb617db041d828ec3db6173b0f3d87c1c2c4e08a706738265c2c76177b04e38349c3d4e0917055d85c9c2ece0c07051387a5c2e6617b32ae5822d42cf2160d0ae987ffc955658ab04af906ac18ba1d73244c506ae3ffe095f067789c3c168a098d052f9a0ac5b92085f0f31822b419a54aab8ae987ffc2bfe081f138783174131a0b7f0eb992264d0560a7f05a2822b496a158ab84ae8274c2ba6692b31b289c3c18ba1f0d04c6834743ae617733c659226498a6682b2ec594cac96570d431160875baa65747733195d34acb255432b840085924142222c10b6b534ae3fee167704bb9fac4551a0b452e28564ae8f164614b495c7ffc3dfe160f0b97830fc17de1fff053a9fac49f960b4528ca950ac2d9a4c2b0ed68274c1946089b064d8302c2c16165b0fad90a942c654c2b85f59bac42fd5542b8fff8263412fe08ad0fdf9a0ae3e9a08cd046a8778aa057164915b087f0c159208a30532893229f970c0106ae8588c91321f130b5e895843f06) (ReplayFast.packedGroup 6 0x99f05af85e7cedfa085f273b9d5dc18921fbb04ed975de3cf608fb205b87b22eaef0c010f24878241a121ec90f3d855ec13b617db0fdd82f6c14920a4104d882dc494294e7795099962aecef1e490bf282d14128a44773c3b833bc143e28810bed855ec198e08670f6482d94152a1ea53872859d4ba35447797db9f36af0ef08010f2482574876e1e9504ca858fc3dbe15df0b778787c3d5a28811d8085ad42fb665090abd87b0c3d920b6527d38967418dd43b78600879242ba66d370bed855ec15f60cc704338765c43221ec90f94902dcbd1653d92a248582416ca1eef0b1b83124152a1fbb043d87a9413b61ddb0b999c3943db617870b1d87a74ba360ba9067a87dd43f2270b71ce4829043f820cd1344d859bae16f0c011bea82dc47c0140b78600835743c12169d062494c943f7609db0ee38229c134e0b170f46878b43c067d37065085cd2fa6f0ba913309d16ada6f0c0105ed831ec14920c49289b97a2c1a120b09052082dc411dd5137aa249e392c26f08010b2487a0413020b31045882324121e1f0f0f00857dc17ee1ead2e1b85f94128a638b2c949f0de98521d76ae1bc59e4ab916c37840085924116a7ee70f40826042e621f3104648243c3e1e09f32df385834a4ae0bf70ae8879e4fd624bd73c3382c34a5ae1d771d8098f5a97af1ff72bb99f9a411a563d78f249ef749b460b09062487eec10f60c7b053d8276c3bb617db041d87b6c2e761e7b047d8281c2d0e08a704d382c5c14ae093b06838761c148e1fa704f38331c2ece6356a96bc792494ae7bdd26d19f55c18921fbb043d831ec14f609db0eed85f6c10761edb0b9d879ec11f60a070b438229c134e0b17052b824ec1a0e1d87052387e9c13ce0cc70bb38301cc6af0a272a6d87b22faaf0c010f248274c3c120d090f64879ec2af609db0bed87eec2f4e1d6705ed829249a4e0a410f9982dc4fbca097704518798c11360b5306058284c63fd4a578ffb95dcc66b9525786008792413a615d30ac69d99ca2ce0b0d0f3c8b72498564e970bed82f6c18f650310524831243d921f710bb8879ec12f60b7b04bb8b604148209db0eed828ec3aee0d09055087c843e8e1d6704438799c2f2e6e170ffb859dc1226654722a3821e416a60a950ad287b0c18c61733045185ecc87c94e978f248274c2ba60d3b045d855ec15f6160705838321c2c8e0cc7043385d9c2c2e1d970f2b87b24cd360925060a9b05c3aee6e170b3b9acc44c260c5d0ed985ccc2f6673170524831243ee21e0904bb87fdc12260b5306319a9c2e62f1fbb043d829ec13b61ddb041d87b6c2d0e1dc704538269c19ce0b170b1d8761c3d4e09e7048b8301c144e54db04c699c6adc2f095d0fff87f0c12a21fa504518226c18161e2b0b559c864110a09fd04898284c3b5a6048b60bc574c76021609062487eec10f60a7b04ed8776c10761edb0b4385e1c114e09a7067382c5c3b0e1ea704f38289ca9b6098d268d56f9e3c9215d30bf2935a4168a09450bed825dc3aee157b057d8331c3b2e21910f6482034b3cf160905b282a543d4a17332d0a87a74f0097ee78f249ce9c13e6160d2b339d99c3cf2516705869119c168a0945040f85a7c3ee23b011440829242fb61fbb043d829ec1a7608bb0abd82bec2c0e0b070b238331c10ce17670ecb8795c13b61ddb041d87b243db616870bc38771c114e09a7067382c5c2c761d870f538279c122e0a270b0499a6c16ca54db0f5282634ce360999149a82962a2cf21910bed82f6c18f60c2705249c69c189176678f8694422accf46670f3c9119a8ccf1e4905a282514103e169f144085f6c2af60cc70433886443d920b0d05b282a543d4a51baa233cb72480057867860088644822217db0bdd831ec2f8e0c27052483124df4f64a7203453e9e15320a5913c085f6c2c0e0c87066382ee440620a94b9d3dfc9c432217db05ed856ec2f760c7b0ae385f1c184e0a4906249c69c8d4d59a784568edaad34f1e130f8c877f2e34f0c010f2485dc4a0620a410f6485a843cf617b504ed82d34df2146a7860087924b94e64a7052082bc414121ec91428820147c7d5ca7b253830041aba0a410b50947cac94f0c0105c087704533a17b50f9a878241612469932888f472fe4f0c010f2482034161a1f0d361d82924189216f12a93878241a121ec90abd85f6c17b641d905205749e2c660a1305a95349e2ba6091d11875549eb90e45472b639c09c97a27c271dbf830043c9215d326e387aa414125065293282a542b661f4704638276c3bb61edb049d826ec148247d10ae0878e2f84f1e490b04835947e914c278400825743d2a1d9505ef8577c2dde1e63045697252e04f0c150552830043c9243c726e3826a4141261c704ed87b6c3cf60a410ae08f8fc2fb60cc7043385d9cfe3143c78f248582415322cbf0f645371e18021e490f64879ec12f609db0eed87aec17760af105c087c22c38f17a70eb39c16afd8f3e150ee657b1e14be085f04f9822b4942956c7860085dc4d18e0a09268382904169a1edb0aed830ec13b61ddb051d85fec3f8e0bc70f7383574f40616bd0f9a937f2d18f0c010f2487b243cf6097b0abd875ec16f609db0eed85f6c10760a3b0bfd87d1c3ace0bbb04438799c17b62d810f0385e5c14827ca50f909951c50620a94b2a3de91c2ba545478f248574cd48e6f07334d87b243cf6097b05bd8276c3bb60a3b0fa38759c3cce1797054a9e91e11ca723b188d5a91e3c920d5d0ae98588cc70e09a90f5485aa4af0e6087062e8759c16ce09db0eed87b6c140e1f07060b8291c55361f590edc82e943f7216030f198308aaf0f0d5d0ae98588c152a50650fa3878cc13b60a0730a858e1e18021e490b1187b243cf6097b0ebd8276c3bb6083b0bfd87d1c2f4e1d670f9d82eec110e0d470f338285c3c0e1f59394382a541aca08e50f8487c84deca7a0306115ca1e2ba60c152e8d9e32c5a6a0c5cae43c257413a61e79354d9f36ce5760925060a9941cb47609f3253d82d0c9dd56087b35d9746c55363c810bd35bc1e2ba6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x234d311fc7ec43b01423f99a89a144131d5c3f9b1885622d87f0c0106ae856641332643fb8ec85af2887f0d5d0ff482064f5d5683f8b8582c2c6c61703fb61b85834c07f09f33ea785634e3be67df04e785e7c93be0a5eb3efc200412ba65df04b4855a43ad20b690fab87edc115e1eaf0417878bc155a3ddf0bf28a37acbbf7b2f2cef859e4c9bd59df8f6f82ab417bd49df85569ecbae3bf0c010f248574cf7ba4da327f491cbc3f760c7b04ed85f6c3cf608fb04d38295c2e4e176710c887b243c12169d138d8317417521fed204f85ccac9bf0c010f24955bcdd3e1ec90f3d825ec2af61d7b05bd8276c3bb617db041d828ec19761fbb0bfd87d1c164e1d6705dd8221c1a8e1e6705ed8781c2f2e0a49062491cbc3ee217712437961bc5b020a413e5287f043e424c5f202785fb418ba1e5d391d82a54124a68b1252f82ab41a6e1ff735cf5297e2c9215f70b1b859bc3f86095128158252467954c5fa7cf82afc3dde0d1f04899e67c152a09d30ae99ac1cfd6215a505a985ccc18c617b3353853e7e155a0d370ffb857bcf33e4b9f378382a52d73f376d04b752e7e2ba616233ccf82a54fd3e15a50b1885ccc191a165d1bb685dcc10f2096ebccfd951c15ca723b0bd983174b8361eed0b929647afd3f0a950fec82962dd3f0c010ae987ca4a06217db057d8591c2e4e17670ecb8795c432278ef334d82494182a731f3dee93fa43c12169d239782ea418ba1fbb0ff68276c2e6609a7204fd5c7cf66217510518829042ee25b1eab8fc35743d260cf3050182cb2b63f0d5d0b5e82754f2e1731fa437961bcdc3e54c10552856942f6670e50f769147cb23e1eeea28fc2ab42bde591f86518274c11360c9b06058582c2cb61f5b26c9858cadc3f164904e99f7bc155a0d370ffb8328c11360c9b054d8302c2c16090b052585f2c2cb60ccb051582dac15920c910eec82f642eb21fc32bf782e942bde1f330ff6827a42c660c5d0b3283474a72957ef84008257411f243cf22d787bb43b7a1775056082ad46ba21de8bef7c20042c92095d0afb858dc157e0ca3044d8326c1816160b052585f2c2cb60a2b053582dac15920c910eec82f642eb272ef21e787bb42eea0ac105de83552e5df09d305d287bbc3e661fed04f4858cc18ba29290b328304c1a3a6ca4bc77c30041aba15d30bf690f3c9a0e5265387283174189215a504d985a743f76087b053d8276c3bb6083b04538339c13f61ea70603826342e9a6c1b0ee085b54cc61556f8f2485794168a094504a9941bc3d9250310bed82bec2c8e17270bb38765c3cae2191393785fb4879e0c5d0f7785a74155a15eeb937d9a6c182a646f2a6082a943dde08ef055685824a6b615eeb237dbabc90de67af2c37c76fc155a0b7ea437c26fc155a157ea837c79ec2af609db0bed87eec14921f710bb88b60411dd67af84e98574ca062669b0bed8305415f616470b9385d9c3b2e1e5710c89babc8b5e0aad34d787bba8b5f09d30ae9857bcd35f43cf0f5287bb42e660ca30bd98226c4a0a0c9ab757c574c9fd21e090b4e91cbc18ba0ba90fdd821ec3fda09db0eed85ccc174a16870bc38771c134e163b0ec387dc4f6620c0106ae85d4414620a4127978264c188a0b2d06798580c2e694f2f8fbc8e7243fd20d4d048251cbe4d820c00bd97d433ce39e432eb597c200412ba1e9504ca9d33c3dbd432f840082574b05e692f0f4a826542d6a1e6b048582a6c2cf20ca2b497d44bc2cf25a3ab897dc8ec1529512f8f248574ca85e1f71052487eec18f609db0bed879ec132e1ec921e787fb42e6617b33e178243c2cf25448be17c59e412ba5449302482d74ebd1542f8b3c9e0bac85f0c9f19ae855faf05f5b8b2a24560be2f3e09bf0f6f857dc805e59950f77500be3c921f71052487eec18f609db0bed879ec132e172710c887b24879e17ed0b3c9773cb5d943cfb87287a94a4c95dcf84ae8574c809e669b0f528b7242e6608d30bd99829416ba6048b8e7c79242ba617e505a282514b47642cf04df87b7c2bee78e50f778347c2fb6157b057d8331c3b2e59e70f6450b3e1002095d2a6787a54132a74cf92e485ad2a99f08010b2495124166208b1048796e2cf86e75e8a867c257413a617dd0b5187a8c3d6e1f0f0edf8354c10b60c5b04858342c3d160a9b04b594d3e3cf22e6b31f48228afa9f095d04e9984dcac9e17dd0fee85a8c3d461eb70edf829fcddfa0d530bcd8316c18160d0b0405825ac3cf252a517355593e1002095d3b3b9713c12d215690eb482da43eae09cf04579fbf47bbd5c4f8b3c9513ad89f0809159a5313e18263e28ba27c7ca43d91544fabbb9de3cbd16704f0b1f8577c6ed60bdeb827d962cb95a604fbf349b5a2809f170d10c892dc443aa3651342c5de3e18020d5d0ae99ef749b46688f10c890104822217db063d8201c14920c490584834248d320a410f3d8590416e215c104ed8759c3cba165d0f7682a742e661f330ed982a54a73617a535769123cf91e1eef068f832fc3cc636d12d0187af42d797c8f8400961343e221d8111308a3d414a217d0a247c200412ba15952ecd5a23e10020c010f2482574eeee09db0fdd85fec3e8e09270bd38759c14920c4904d885bc43c120b09068487b2412f6157b0ebd8776c2fb6083b0efd82f1c2b4e0bdb06538789c14821e8d0b2082dc42d821dc10ae09e83c3d2a1d950f6f8577c2dde1ead3e4a5e83e1002095d04e997ddcbefa76f70f56824dc163e09ef2bfb9349c3e667eb13ef29613411461d81044d87f5418160a1b0f8d8596cd34e1633061e8284c2cc60b52abfbdfac4e9ee0a9504008357413a615d31b68829642d7a1735048c925ac4eea1d9d0ed9858b42e661fe30bd982d4c18c6584d0b198760444c21e5b052887f542c161f0b0b905dbde1aba1eef068f832fc3cc67eb105a987f8c142660f71b6885af42e6a496b13ba876742c5974f7860a835746da27431052c85af42f321fbd043e823944e9160f784e99349c3e666a70afbbd51243dde09bf34ca5dddebaee1e48abbbc79242bae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf68104b6831b417ee1ff70fca827cd9b8216b5041a96624943a3f14e6e0c97242fca8f40fae0c300528820d5ceae0c25b5fc8195c18ac4a67043b11a5c186008792418920a493f8cbc903b3830a996cc066706100216490ed885ec4491189c1d1209b9b51082f4c0e8e0c79242af6160706438331c10ce09670bb38585dad828ec10f64b3b063eca6b30c760c79242d9209a5389775b062ba69841062e878cc11caf441048e7eb0617b622b54c6076b062e4e9ac1864691dfbd58308010f3c8e8b444c282c112e4a8304136a1eb5062a834843b0182c19b9a8596c18160a8b0b35830c43d6a0d111df063306d51280c0fa60d18b42fb608670bb3830043c92231f6060935ac18927f193fbf663063db60c3b04ed828ec112e1ee757a06c3062b420830e860c27cd3c82f64120b46830651ea0830e060c7db4801980c1840082574136a1eb5042a831553681af418f368bf0594818f418b35879ac12d60c0b04858342c15360c5b0469a9a0412ba0cfd069166d063faaab40f5a0d35ace07dab418bea8f903968309d304758596c2c66089d05e185fd3c68308010b2487f8410220cc90b3ca2503ba834d6b301f675063bb215d90692877a39a8316ab0f558302c2c16089b0f2d9e0c3ca830d5d26ff8310c16fa0c74fca0d26549091b94185458562c1816170b0b2d87a6cf06189418fe882a2c2b160c0b0b858596c3d3637353c1860507bc820b56ff20f76041491be4185e2935fbbc834d6b361b6790612ba0ca31ae482a6c177a2f14fb20c2575cc820afd0b7e8d443cc83095d04519942415361eb50485857f45ca19a41b07f85973d483a4410f646a90764821ed2e520c5b4d148382410f697c9063ae27f7ed920c35742ba608930549936fb44830bdb118f9a4b304830d5d0ae98238c2ec616bd0f8985ccb58830bf1311f7310611362160c620ca2b4b2a1f44184d282a5368836c3f06ac7510610e215f8ca20c5a643d32643ed220c907c2ba5c441867c875e308834da31b007e106187636d50b5e761063be20898cc20f86043eca54c0d420c2f0c9ad9c841858887f4310831e7b0abd8276c2fb6c380c820c20042c92095d04ca8565415ee0bc304518226c18160a4b047582b24113a1df4dbc0c87047452ad80cbc0c75dc3c3e26d1068f71e077b020a48c3c0cd804132e1d970bcb9368c13b617db051d87eec17b60b7b0524af605bb0209b1261370e062ff608970b739efd37b0362850f24776063c9250310eb887b235b03080104ae855a43ad22ffedac0d00355d020c48cac0c20042c921e651ee082b230b030c6504427e6062fb60bdb118f766061aca0b84ccc0c79243fda0c5d0b4e87b243ae2456b2ec17460618f60c2727bf786063c9215d30abd85d9c3b2e1ec912aa831733d03095d734085be35d031e490b0488944e951f6818b3cb6a036d0316cb0b55822642e09e6818ede827e34d0309d304698334cae221fb3069176a061abaff0105db9c3fdc90208951b009d7a4132e1d9705cb87af4118a09db0bed820ec2ff616e70b5e88f4415d24d1104bb910fc2f062a310afb792074a02095d3af496625910209790b3b8770c11462c312848722062bca174506a2825e42cee1dc304518326c2c160ccb45807fc063f32b70105798d8043b2e4da30bed87fdc9ad2604edb80e940413e675e904bc859dc551a2ba104518326c2c160ccb798085794168a8b018ef492193e60309f320b49fd94ebd2365b3a40825e4181616770ee185c8c19360a9b0b058242c1996085b0669926543bd21f1116d26940612ba0b5d0f5e87e642c1ae40104f9a08054c0228f506518226c15360c0b048585b2c2f961e2b06458212d3c020889283467806176e65292c28857943c8a0c994b00b58062eb24eeacb00c7f0c12a21eb8d300c22d574020bb77d00c2d84b1fdba01842a859d419460a9b0ae88242c3cd616b50b1182f54191a1ff70b939d34ce6e182018ad08328c1536090b0425879ac2d120bb705f0857dc10aa09b4ea00c7d343f9a1f88f200d7bfc97fe17db05ed831ec9bfe15f704f9821546b920ca3064d82a6c2c16090b05b5879ac2d6a0b6105db87c4414920c490bba87bb43cba0bd50eb387fdc13b61e7b234c52ffe8efe241105fb87bb412aa084d06758dad415d54dff86008357417b60807061385b9c2d7a299d0bc1821d41a6a0d03052082f0412b15eff860085684b9fe15f705f08278415c20bb7052082f6c2fb6477f04f9823146792527f05fb573feb1fe231f05ed85f6c8efe0bf7052a827cc765158ff85db85a24a1fe70ff8ff2919faa1ff39910425583fe3c92707f0ae95fdfe3d920a0905205bdfe1a6a0a40a7bfda9fc14920c490eb89c69a8eff1e490ae9855ec2ece1d971208859743fda081d303f5f5fed4fe4d7eaebfc584c106a1dcca6bfc792472da286d213f82924189217db0abd85d9c4822165d0f14826a43d917e7f84e98774c70d60b22a73fc78d4126a16bd056a829028cff37350b2d8eb24b0a16a7f8600833843dc20a40a93fc298c80fe0cd2a13fc5b9c152e5fbeae3fc79242ba60ce70b738276c2fb61d670abd8765c4822165d383fc2874183a607f9a0887b2280ff35511f8a5fefe16260c3cafdfc3574b77e5a190f69821d418ea1e030abe85af2b77f338d06ae5aefe12ba08d306698584c6aa963bf853282aa2877f0d5d0ae985a4c19264dbf8b5e82d8c2e6555bf84008257413e61f030541986c4fa7e7abf04ca876542f1e15df05ef85bbc3c3e1e630bf88244cfd8e1752bd5fc200412ba6f3f3c5f912fc16d20a8f0f178333c2d9e1e630bf88244c2ea639512054512feae7e095cbc5fc253c2fde157f064f8798c10e217f1048985d4c7a2a1e88b79fc2574145e087f2b9fc30f41436161b068d8302c2c16170b0bc585e6c3d560b0b2a9f5f4fe9a7e0c4f0b5685efa9a7f08ad04d68293aaa7f08010b24944fc9c7e17310f98875dcca521704a89fc24dc1a6e1ed704eb978fe3cc66e3f848985d4a9c7f7a3f062782c7c2f7e17f12e1f5e8fe1002423f1b18970fc3b12) (ReplayFast.packedGroup 6 0x1db55148824bc46da46b10f6768a463c9215d3171a87b242d3a165d0eb38276c3e0e09970edc85ccc2d527651059665247b12215871c028276c3eca0d65047297593b1231605185a85e8c1362c8e10669622461486909168486c2472c220c2ee848c9ab42cb1909184bc8233d4123160d19688bab30123160d3f587fc46158a158edf88c5c948549df11863a821d51e220bc105beb0a831e230c014b88879643d420a40cb88c3575b6220c75043a8796415aa0d030b5e76c4689ca0d5ccd88c2a4dfb41eb1185ed85f6db6422191047289ebb6623095d04e98250c1466087f04a7827cddfc1fd11a3bf85f6c17b6d180ce88c7c342af21de15250734463db60bdb061d8276c2fb60a3b044b8765c3dce2fc10f6990efc2da5d911844282c841131e91184ecaff843bd1c9118f72857957fc2334cd888c30041aba08190ff4a038342230bdb6088c201c2dcefe1186acbd70416b1de1186b288cd33c2308c50b477b8461a1e088f1b00738463ae21728c708c3004189240456b08c2a842f319611846ba6043cc230bb704b6b60438c2309d306698234cd77e086326276684610160b0b060585c2c1136179b068d8234c19a64511190468846125626f11b9a6084613e62895044d8326c15360c0b0b058242c10161d9b0acd8212c10b62bb104698ec5419a58411f91085c8bf0230c0b17146e046181a94e0ec08f6f8417ed98118b3abff83d0230a5b1a186a0463d420874e408c3034194588118fd88a8a419a60a63043191e447f91a011928a8286b802308cf04f98a053ffc31e0d6a906ff8610021dd90ba082763dfc308010b2482c8c11360a9b06058242c10160a4b0425876242b121fb105d889223b7c3ebe10506a6383d7c30a0d3f586af8613a6e5e154308334cd4220c630b199fa4412b60b5b06058242c2e16178b0f058252d2b81ade184ae85f743fba1eb70f879000c169ee5e18bcd8296c1816170b04058312ce0a1d9e18b248274c2f361f9b042d8296c1816160b048585c2c14960d2b0b5587d6c10d60c4b7370858cc18ca0a13040a82c94159209f10f44b11041109e6e18b248318c2e4a0ab30ef69d1e375c3164904e9834944efe0865063282b242c6615ed189a74b86138ade411b008265c2f2e09db051d87eec16f68aa0ce70c79242ba6157b0bb38e88419da0aed042e753862b8aa0e0ca70cb72531c1e4e1843182294f321c4e186008357418ea4e7f043a76386df4e0c00cc70c334c10c60a633fb2723862f362a297870c302c10163630e870c29a42b8a0c48f070d669c1945a0e1d3d0b790381c3165b2c1860387f0820a40ffb0c2a2c65a2df6186058286cc8a1ef618f25a6d8456c1cf618ae982f3c165e1daf2c3c75d861002932104a885885ccc1c761844d87a6c1816170b0ac5b018336c33d3132287ad865d5a3ff532288cb4316c3095d15d085ce4137a15d8c9b0c20042c922b615ab08302c2e96165b1f308326c1536160b048582d2c1916d960dab0c20042c92088b06a58226c7cc21e5b0b0587d2db2c3b1610fe88244416221f61056483084c77db1618b24877442ca20c510564b19843e4a0c7106146f9862c922b610fe882c4415920a654b00878ac12560c0b0b05b3103ccc3c6615330c24443fa1c661840087604779a1f60dd30c794414a22a60cd30cbca43e45ea618f0d8346c1216170b0f2582c2dc4c1d2618618820c5c4c308010b2482c441222346cfe30e89048c5a884160609b9b42fb60c4905248219c12ce1767354c65186100216490f0d8346c1216170b0f2582c2c15923c210ec06a18614361e1b068d8302c1216170b0bc58792c161695c0e030c30c410620b1104888c9b3bf43080171d082573df431fff3228b5e84187d8fa185ed82e9c463e08ecebd0c5e3c1306cf20f3d0c5c554f4308951b008265c3b2e09db0bed87f1df141eba1854e85a75d481cba18586971fdf942a5a10bed8309de541e3a18f4a826542b2a0d015c507f6863db60bdb061d9a66413b617db051d8225c3b2e1ee75520756862ba60bf30af985ccb4b430bdb1a7485f6c2af61d97307f89043334309d3044d82a6c1816090b0b2d8216cba4dd1a18b248274d8e42a6a1482082f0c1146089b0b4d87a6c18160d0b0b85823ac18d6158b0efa830c42ce6352cd350c592413a616330b2d82d6c1816170b05458252c709a0c30c550c27158f01f2a186008357418ea08750baa87d5585436f7f0b5e60a871e420c00fe50c55ec2ece1d974d2089043d943932104a88e4fc11d58ca184c1bd287bc82dd40da50c260cd65dd4a18ae985d9c3b2e311ad250cbe042fb684a18613be287ca823e3edc50c7e65fe421d6b0bb587dac1816090b0b8585f2c11d60acb0b15a4c842eb21f114ea07fc863e221d74df90c27b410c6af211caa87e335e4309ed0aba73c862eda1edec790c2b8413c20a40db90c7c4418622da90eba79c8618160a8b303471c863ca208311f3ab2d037643c1210b2476c8748822190cd90c29a4685a7d7ed590c759c2ece09db0bed879eda6430c7b6ae064c8612a21fc305fa68c86100216490418830c41a2217111a36674863ffe09cf04cfa888412bd8d2184008257412d27c10ea90c200412bac9210f4a82654133e09b50b358302c2cb637350b3c8d4539243080104aea688412d21d6970906448612f227fef090c79e475e9a121947a830c38243165b05ad8302c2e160a8b04a5830c41062171111da638862b1240a914a885e2bac431e7b0abd82dec13b617db051d8225c2dce179757a0668863ffea2210b078257c2cf28cc0f910c9a241135b2218fdd82dedab81922185f289b546e69a2218b248274d08421fc5051285ddc3cf21f110eec830ac14560c0b0b058202c2d167d84f210f75045102c421915a8d803084308010b24bab041a620b310b9887cc411620d57043b87ddc2dee0c0f06878223c3c0217014fe082225bf831e797d0067f06176e0a690ae2857443cf2b3c10ad088c7c3db60bdb04ed85f6c164e1d971b00827cc2c4625c904da87e5417ee096d4d606cf0612ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94505a28287c51020ceef378c31ac1a16169b065161bc612ba09d37738a13c412860d4305a18243c2eba0add04df85c8d7c82fd116f208226c19360a9b043f8302c2c16090b04f9828ac16d6085b04bc875bca736c9117f9082e3419a584f1ef38aadc42cea3a2d04f9b9dc5d682d7717e88825e521e2e0f14ec8643c729c21e6ef078c20042c922b610f8896854194608210b288326c3b020ac90b05bddc612821f2529b875dc612f27a150b3779dc62c927d7f44e0825e42cde2b6169b8968543e4a3e9cd5b8c7f942bca1f9946b89f5fda6e308010b3aa68c4745a89c104bc968549dd6166f0410bb5c62e721d8104a0921931ae3eb414cb8825e4128a0b450b37a5e043ddeeb61144085f6c8efec970ccb8ff4453462b95164b8c5d9c4822165d0f76834751662093935b9a2cc465a29360ff38e68c4745a2d6cef38c2005c4e21648f738e59c564e1ae718f2487b6c713a34e904ed826a48b45967184ae8274c1286090f0b9182a6c3d36366b048585c2c2cc21e6b0ac5996241369b271840085925d582e271859885cc43e6208b158587f1c613e64870de38c79943e3a0aa8ce38c257413a616a30f518568c18661f0f0ad787cfc2dba1e7963d8829143fca160d7438ac6c41aa5e8718ad0b41c5e942b3b106a97c1c615362c210bb7741c71f621761113085e8410160a0b0f058302c2c16090b054587b2c3d56b5b0c7d8c76fdf8c209790bb787c4412a27065065171ec7136215a10ae2a334444c21dbf0486af6c5bc8209f30fa9acec610b6090b054d8228c12f21fc30bb760ec63f860a650b5c6f6c7f8c209790bb787c4412a21fc30fe88bca42e45b5b18f8887f443ba20951322685dbc113209c904bc900356b020c490b4f85bc4815189b1848687d4d6363179b042d8302d3721e1b184ae8274d69620a454b5885a8c18661f0f05a787b14103e09f30669ab785e1c2179acb58c79e42c1a095d04e9a2ac41286090f04a785c8dae62089b1344b10c31563a2b10bbb8763da56397d10bd5bc3850061a2b1ce58b72c413e61ec57ca08263bb96399317418672c610021649059885cc4176e70ff44e86d2c61002164963e882035126215a1485882cc42e621f3104588232410ee16f7048787c3d61631e010b80bda032163d7316f988763c3cf2af30c058c7ebc71ea09510b5c77cc63cf2fb3105a7abcc66c62080b06058226c13e60ca2eb98c257413a6094304a7879e508223630fd98c79e532627a150f47a4cc43fca15e54598c328c11360c0b0be5b58032663093904f98328c11360c9b06058582c2f96081b0bac93bad702274813fb28cf24b1e235b4ca98c592413a60815043283194159216330ef682acb3263b2311b187a4c613a60cb30fd1ba44312631679040085925fc620b310b9882324121e1f0f2c7f7f8c613a6ae314b18830cc13e6da30d718c257413a609430519b1d842e45d631b2c48d7232c63aa310ff2857942c9209d335cdb68c3746331550405768c78ec20ca2cd18ce8b5d6a1ea31cd889f8635463fc310ec7ac8c451ea9430d918c202c3c165c8906058242c1136095b2c187f0c62c9209d3741887f14144a8c3173908202b186394310b458582c1456246cca18c20041862270d0418710c615361e9b048585c2c1096158b7be87a0c62c92cb9106058292c2cb63735601887a6c5d32170b2265700c781c208a2c018c5eac10d60c6b06058242c1a16080b04258262defa3158946e887623afa39d210bcf65f462c9209d3041289db38fa3ad9172e88592413a61fc5041285ddc3b1e1e7904f982314102a17ab0435831ac1816090b06858202c1096098b1b18970fc3b12160d46e8c20041862083105a08ec932ba30b614c08797461002164958e882cc42e62090f0f8782edce1fe1e7944e8727461a1adfc0c4e8c2315b0a21e88d8e8f0b442fca1fe50af282314169e094f0fc7abb44109e0d0d20247bb46c732366ad768c2004121adad104bca76443d1e4eeb0f889685418a2173912d2825046931dad1d568a6b462fb60bdb47a86ab46198e17671208859743c9215d36d908864411e632aee168c257413a684d10b5187a8c169e1e796a688d8c519a3080b060585e6c3ea5d4d18b06b2e4418161f534dc88216b09a3095d04e9a9d441286093f04a7879e5eea2b0d14068826fb61a30d0d0b9182a6c6cd6090b17e48a3ab01a3b31104f98a0548efe1d6f0bed825e5d6228f51c150a1283eea3363104058302c1136090d0b9169d479aa21f8f0f3c827cd56a29a114da8c2435d6a3321f55c86ad462b429a1111308213c121a2dc978a88234c189e7e6923bf8293c2fb64111061385b9db622c4e0e6a8f79443cf2363104058782c1816090b044d8256c6e6af9518b068328b72a317db061385b9d62a24dff6d8882b5418e9f15184f9a538362a30c0105ed8201c184e16e772a082905b622a81104ac779462cf2ce50cf28c59241592160d1e107394770a2c45106058292c121aab90cb28c20042c9209f3140ab61443b121589046082d042b62b85106058292c2f960ac90bac822a465ea0bd0d128c200414361e1b068da80441816090b0b8582a2c2f161e4b0585856243b0216490f78b1e441591c45184058302c121acb90dc28c58359721d8518bc58312cc9220c0b0b858296c19a670912b887414612ba80510625992442e16e810c028c592412ba1d890ac482ec43de20ac905258302c2f3635290469830f419fa3470d3c8c7ba43bf1c7918400859242b9215b11d9282f433723090b75c8c7a2d80c1ab91947aa8c83972308010b2482a2c2f160c310418876242b1215c905a08788411522a60eec8c25e414dd9d91848687c454241ad918600835742ed21f690474833a410ee1dcf0557856bc10821f3d0b47879e53c22ae9158c8bc64412f2c010f8c8c27cd0321b19184f9bfa450322c01155f0a5244159d8191cd088d8c3fd23ee910567a68446c62abe0f748c5a949061ae918ad0ac2451122c01104f9aaf8412f20acf4a48830543d4a16a510c885f6c100e08470ed387c5c2cb2) (ReplayFast.packedGroup 6 0x89a984c1a8885195281a8e8d4c790c1a1e0caf0baf85ffdad5181a9c8548a03414361e1b068d8302c1216170b05458792c1616e6a8eb54f32a5a552280cf354c89854641a6a98faf82b7d0d53098366547eaa7f3021d96dd54ca03414360d1b060585c2c15160b0b1130a72a41061d2a9850d8346c1816170b054582c2c44c2bca98418ba98418619ca9b335bb2a614a29460d654c2375bf41cca9f444b342319530aad0ffb7d2a6155a0a5eda54c22dc3d6ee340ca54c5e7d9a11e4a98f248574c3c661fed6a5085a743d921da567087a2a69fd2472ed454c304d5081c8a996ca9494311531fff0f5f87efc2f5a097ec854f3824745a2260d054cd56c2c65c0a984e98286c2c361e1b06058582c121617ab0f558256c4902370f044275ca7829281492f4579ca63ee20a48d394c79242af6160706438331c10ce17670b0b9616c3d91cb29845abb4a31653ba315ee47cca61002c3290b2474ca6100216490406b342586530b310b9882a245862c810ee94ce8b45adace08f694c214c2cf21f994b1485834b47644675c94822242b8ad4e148a4aa8a56811b9298f24a44a42fb6157b0bb38765c6c02477f0b2ebae84fa7d912986008357417b60c270b73b6c4589c20875063a9f4fc11aa0cd56150638a66c62b1b0fb14ee505646236317a84658a6101a80c97114968ed545244675a04ae50412f292290b3b6a8a6512a1e9b04bc85c2c3ade158b4914c2544d429e22984e9a6f2578520a330487bdf23785308010b24b0f243db60c3b04ed828ec2ff61ee747e485cc43e6208c90b808b7259a82c8116d888226c1936169b06058582c1a160a4b0be5822ac3eb60c6b46648356412327a150bac859dc15321d777d64902a31f935a3b5a047df2768122895044d87a6c1816170b04058562d286236317ee4b5cc337931f0f200185e6c10b60c0b04858202c3d1694311b18bf724169dc3c996e4968edbb91fdc98ae2bad037b9336316e84777261002164964088226c1936169b06058582c1a160a4b0be5876ac19960a2b045587d6c18d68cc9666485cc43e621701676485ab4135a1ff705fb9e8542eb2167757648314dcd92e1497498a39235d938ec905a973b27bc820bb6c764c5ab4135a1ff705fbbeb25cd931d777564835942fb6f2c8fd64c784d6d0216e5277566b2768820b58f564c201c2dce3e3f6d88ad103e5931e490abd8331c2ece1d97054a89c3c124a1ec9040a87ca42d3a09650bd9b528399937a157f8463326100216490ae287b14158af0c90b9887cc42e0209770ebb9e855c2920c530f0993a442dcab680f864f34253262ff1104c7b9b858a921e634cd0603262e2a08951b008265c3b2e09db0bed85fec17b616e77ea4968edb6924003042db6c441216fe1178386ed279b120a48eda4c20042c92b40966a085cc43e623e3f6d88bf8441ab21677048c9b0fc58c21d76fea4c257413a60b43144a8226db6220c0b7f08835643c561d6f048cb952612a2a808d2a4cb5b54641c54984e987ffc9856c8110ed68226c12260c0b05a98596c18c616330632aa1032293d64973247852616a60c634724705262e2a8440c0a4c5c546c0209970ecb85e5c13b617db051dac8831c9316ab0b2da16044b81d64985edb10855ce1e6498f24b0925e4921fbb063d8d08413b617db04cb8d805fa22eba12bb97c92614920c49234c95dcdfa22c4216ae0709263cf6097b05bd8276c3bb60a3b0fdd87f1c17760bc70bcb82924189236017e88b6384aee5c449c14482bcc2e2a08951b008265c2b2e1d970bcb8276c3bb617db051d87eec2ff61dfb05ed85b9c16f6160d47c477e2713a20bb6cfc4c200510221d815128b41431f13095d04e9a36242d461ea3061987c3c2b5e1f3f06a985e6c10b60c5b06058242c1a16080b0f4582a6c12d61e7929a7ac6c43b7e15a11b1882d3dbb13db114ec4c2925fc220d5966c4ce9051c218d89840085925a3120b310b9887cc4116208c9043b85bdc121e1e010b80bda043cf289d1118f82edbe313ba3143448328ba313095d04e9aea2412860aaf049f8348c11360a9b06058242c1016085b0f3ca59c4137e868904a79a9fc9b464045321761a26118a363162186ea262cf2b4090ee78567de5121d8f0462b4ac3e513231f05249368d1542d5c17b78826c4bd8d82898ae8b86c411129c710b06aa2257e1208770ee782abde111b48984008592413e6988904bc8233c65a22b610f88be82419459889b728aab43d113b23111306a2262dee159f049fbc2263cf27a1504f9b204411360c0b052585f2dfe13175942046fc2612ba09d37cf8a4c2412860d430487879e42e469671044d87a6c137e0c0b0b8582c34101608eb0ac5a50c42b422d6d0ae2b102412f2d7610eb764c262cf2f0096404a182386130a1b12968302c14a2293eee84cc5541016943117948328b9a13f1095ca0bd4261002083105288794552120c0b044d8228cb0620b5b0b858e8b41296ae08d484c200410160a4b57047c42610021ef31b9a961342cb60b5b060585c2c1516094b0418829443ca2ae09cf28876039c133a2d4d188dcd42cb60b5b060585c2c1516094b519061826b476c208fd04c7f44193608210b288582d8cc2f7710564628261002370d7fb0825457cc2a6610510b19838413b40905f28dcd4f42a165b06ad8302c1a160c2b0415bd0262eb2246cda04f204411360c0b05259e8557011c409c4e0bad03081316494c0493bab701316494598a6026b42a1f2511da6a0263f860ab8e404c57dc17c2a5f0f804c22d4100298110ad085e842cc2a5f10ec08202c14161e0b05858302c2c16090b0b8587cac1136092b0f558256c1a3615c50b248792412ba09d3195a87f14104a0c250512a02c412f2eb413736935ac801a88415ac087b2515420a4906248287c19de09b10b78878242c8a9e8104429fefc14bda5f18b24823242b8ade70fcf8c79e55de215a178f8a7644463e0be152d0b5f43e3e3095d04e98250c1466090f0b918226c3d360c0b0b858202c1496158b51906bbc62b8aae712d1da1bc3ede3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd70b1f8340574b18ed98600aab45ac9217db063d82fec100e16e75088b438414920d594d64bada3d5b3e4d90f3cb3364c8a20a1b0f0d8302c1216088b0545830ac11361e4b4e6ca9565d9b19cd9c1ac82003d9b328ad0b3bad26399b31d6f124687c443d36170b04a88c72bc9b3164904e9824e5422217db069d822ec2af60afb0b0382c1c190e164706638219c2ece16170ecb8795de2b2af9965d0a5c641392bb590519822dc121e1e790f888923411361e9b060585c2c1496158b25326ed6610026451050d8786c1816090b044582a2c11960c2b0f2587f2c3cf2dd5941acc580416021f611cf0775663cf2b95952ac85d6410021f110eeca98641a4a1de90f00a92634ab3164904e987f14144a246cdcacc592413a615e505a2a2564144ae910c4acc5d65d221f1598afb858dc137e179f0b3ca8c6342b315a10f3cab96302b3eb410ad0879e52951de59dd54b32a33cb328d105457b9670332db98d72ce6da41061ce598b1fa39661a0208dd5c506d9661436322d0f0d659666c620c890630876841416476d15306e9663cf2b8a0ed2cc57dd29519a598afb83435bad21ead05fb629661a1add68f92cc8c7c17b641110bed8765c6c02477f2f456096612ba099f0b1fb716611ba2dad6fd07b16617ae0ab70f1ba31661a1acca8fa2cc58356951b4598680823742c1ab8a0f22cc25e41532de110f838221c13b61ddb0bfd82b9db6220d58e42cc2434643eb498f82cfb4a58891b05984058eafc141590598400970fd58821d88e02cc79e5efa18059cfcc829254b82c4e968e067e663f768f19053d6be662cd29d10e7ccc5fc45b398f998521ba8c50541b799e594b1123af330a1b1d5f8586bcf3309f304c1bc6238f330bb90fc887b0cb0e22750edcce4a656732363104058302c1516089b590c6ce6612ba1f1163b087c8c186208fd0545830f4181609bd0be58ebd4515a1758e6ccc30c4106217110688ae983ab33164904a8a0ec45dc21fd0e2ccfda650b3381993228a8663733309e505f287f946e6a30ad04ad82d6c1216170b0f058252dc3333631693068666745a36314d186066614361e1b068d8302c1216170b05458792c16169a98fb4cc279417ca1fe51b9a8c2b412b60b5b048585c2c3c16094b4d4ccd8c54641ea998f15824ac1816160b05458282c6c629430c94cc30ac14560c0b0b058202c2d1636316030772661112167904f9858359e32cf69045aad2663e22c899524c8560dfce1a499f78c8302c1436165b32288a3d5ba328419710cbeda3913308010af287d15de320c0b040585f2c1436645155c893bacb42a082176b885d63de330a8b788cb74639e33f36905df63c6613b6083b06738301d91d197198f248574c3d92a7290fb2b3b04cd362613062e876cce62ee72905d262c663db60c3b04ed828ec2ff61ee7647468c66c8a20a1b060582a2c3e22dd19840087f44186208216330825041a82a5190605875ac1136c918d28cc5f2c2eb215d90515858ac2c16170b064d87dad92331f2304fabfc83e23308010545830ac11362ead0fe887c8c18a217396330825042bb19e198f88bb86612a21fc34d3087f431c336451050d8786ddec2ff614d0c798674f42dad0d30cc286c3c360c0b0485830ac3f9678f0cd0cc302c121617ab04adb886508320814d90cc7c443e468b610fe8788662c9216e5053282b2416228c190fe8834e43e721dd914d287c8b1833168b0ac58582c2e160a2b0f4d8776416721f22c20cc592413a608a50f92858cc159217c30b2887f442db25991680cce8a43e4590198fffa006412f2c6e90ab7600663ffec6e90ab7a84442fb6157b0b038321d15d21fff04c1991443d7e0a1b0b0d8786c3ada0a6d06058582c12161fbf04bf82a2c2f56089b0bcd87d2c17560adb0f258256debd20d5905ac9e80c1532169958888227cbc7e0beefaf4c274c180e083b053d833643eb289e9040aa3ba501d208a50bc4858cc2de21e515e38627a613a61fff0bd2afba42c669ee9043287c8c113e1ec311b16fba63ffed0e94ac067ba613a61dd304319b8fc12c98ee984e98b884194a1633060982f0d4dd30b1d0f3971ba7df420a8377b0bfd8414360c0b061585eac1136d2e8c574c79242f5208690f6474ba7f9d22e21053282054114a82e9949487c8bf9d30b110f9287f44102a0d390eec6b3a613a60d25040a859943f4a163336488318c609209f8e274def7591d217fb06038276c10761edb053d9ae6391d3f0e906ae623a63d5afc70f874de80c83220b58e874c31941622089f0fe887e45bc2180e98f2487ffc1a4a1f2505f78b8842ae2744ee7b4c292c3c960c0b04858226c3c366451065169da612ba09bd05ec61da62ce2a790fdb4f9bc41029bb69e684ac8c45ad99b698f28bb2a3d6d33a416b086ada6befa09f304c1972b3e6d30aa305ffa1aa3a6d308010b2482a043fc20811045b87adca092280ceeb4fb5a53ad309835a547b5a7ead217c50fbb8573d4d51f569e8d4a7ea5029209837734857141002095d5590bad043c2afe694f34859d582d2a16904b4855a43ad209cf04f9a448342d3e5a96224705a612ba1fdd5cd47f9a612ba0bdd6cd4a79a62af2ba68f734c2f155642fac16b10b4c842fb60cc704338765d40d2167552e0855e520d1ba6984bc9368cf7bae8a927f487eec10f60c7b04ed8776c2fb61e3b0b9d879ec2ef609c70f538245c10ae172723bfaa6a418021e4906ae8574c2fda0c5d0b4e82a743d921ed10b99875c4fdc63fb54cc087f34179a0a410b5e8766413419069eb10ba6a5a641a0698fdd859ec13b60a3b067387a5d5e819fa98ad0b36a51f52faa91b0063ea62b8ae7a9118f85785d3520bdaf3d4c5fb4463e1edb05ed8276c2fb61d67062e85a74153a1e490ae9855ec3ef61d977e5087b242e661d717254823d4463e1edb04ed87eec2d4ed400e6d4e96a4115e1eaf0f178260c155a9810f2d4fd2a51351a5a9c2d4bd2a5935185a9ecd4a66a57353586f64d4766a690dec9a8ccd4c59d51351e9a98bedaa6a62c46dac0e4d4c260d8891) (ReplayFast.packedGroup 6 0x1ec94f0c85b5c2cee1f4f0637a16643d1ea0b90b81afa156471c18585dba06176472a0b8ff42fb965e909be858f248574c17d20c39051c828a42d660d050ac38761c13b61ddb0f6d87fed05425a90fd42f6a1513a1ba85936499143b50b6451136487a23d50b089b7870b1d83950b1e49722c82a642d520d5906228e6542ff5a2858bd5821ac1816090b04058212d390b3631482c7b2162fe21fa5169887a23190b993166847d216121aa198da42c2435ba51d48584bcbf843290b16ad1b18970fd4022c79114c67e2162c1ab998dc42c583576d1d88584d69914414360d1b060585c2c2f160b0b1b18876243f62a250d042c2f84176dc0858f3cbbc13010baf0551827fc1739c217db6f82c2f6d05419f05e42cbbc162c1af628d782c7c554e09cf058400825743d2a09950aca87f5d68b1e7058b06bb2834e0bf459040082575160acb0504b4855a43ad22fded582c24352241cb05f6bca5fe3160bb30563bca2de3660b080104ae879a50ef1e305c048b1843460b89f90444ab41412ae0c770f7ba68446c629b50d682c200412ba8ff90b4a87a54132a15950eca820f43fae1fcf0680823743dba86f9045aba8157c0a1e1f408282b157af217db0ecb8d805820baff96d686041684a2160d1c6d6f8178c0a1649048694154643e7481065185c442d360ac90685821945191a6058406b6b438c0b09d30b198596c18161d6b0486bfc83d40b09d30ee9b6015f00a0a1306328234c2f36085b052d89dfc1816090b0b858292c2cb60a9b0625b90141ac2090d6cf088704b62233ecf202c5924545215890ee48b123f00b1e1f0562b7fe3b00b164904e99094410da0bdf0609888fc11a6179b0605827ac3b9a09cd0af8859cd76720ac8effcf3fe42b42e61957fcc20357141cff98b06b46831ff3cbf96bfca4ee42c6dd7f9d5fca5fe61002d8514d08b1124b87e36314fc4b1de4d222c579055f6afe7d8f2082ee5fcc22d5a7f2f4597cbcb1123a7f3166d7a2cb0fe3c7f315d335ecaf5e387f3080104aebb5e43cd209690ab482da42f9e0cdd04ee9f044145e2a3f0b0a85c543be636010fce8333c3b2e0b975bdc85f6c107616e7433c627e7fdf21e69046b829dc3f9e168f63bcb11242eda0c2eff7cfd16575f2faf90b4a87bdc2f1e86f90bb6b9be3edf3360140a48765c68926a7ef37cc571417c28781505c61be65b5a6b2efd7cfcbe5c9f1baf984008257412d215690eb482da418ee9b78f97cf1de529f2c4496454b33e58c22223f0bcd8302c2cb615c5567c87b14131dacf9dd70bfc4399f3b4f90bb6831b4157db4f98427821b4149d94f98ae285edbc9f30c010f248357556f20c41065882ac43d620c770bdbb1de43bee176d0fc487eec10f609db0eed8269c19ce1ea70b06a024531c208d3066985fdc3fc67e690bd18333411aa080f205a85af38ef30d0d7e3861de612d215690eb482da536f317cf403c82a3b56f3ec797cbca2de78892a3790427831b45b2a9d79055f68de62eda086d2928a75e4149dbd7985eda0a85d5919d79acd3be543daf308016224b614534225c3f0b36821b46c629f890bdfb15e617e296510ec07e5e61002095d0fff856043cd209690ab4875a416d21f570fdb85f3c1a5e172f06578337413ba082f593c82a3c118a7c110b8a8d8043b2e0b970bed820ec17b616e7453ca19e70542e61975648f8fdb622166d0436910fcf57d8a7984068c87d0811b279844485db500f20a4505a28333c17c2a0b96970858543be6b7b8f63cc200412ba09d30fff822d5337217b30ee9aeee43cd209690ab4875a416d21f570fdb85f3c1a5e172f0657834356f021f4f503ca5744151da0798444bfee500f315c51eef7fee6148a094505a285b3c199e0d655bdc88c7c685ee420dbdcc574c3db60bdb04ed85f6c3e8e1d971b008ee1b7773abb90506a42e417866508d5dcc7ffd67721f370b07be6e36773c5b971dca4ee61a1ab4a8f1dcc20042c920d0d5d18b66e4166217310607a274588920bb704b6831b417ee1ff770708304c3dcaa840e2dcc32dc1a1ef9b98686ae8c5b37322616d18666e713720d0f0657878fda57189b9e8dc828344b9290b8e8dcc274d7d7216330b2d8302c11360d0d06516fae6114aceb95b5c8303c1a5ed2b8e75cc7ffc2c1e172f695c6dae61002095d435c825a43ad20a0d198261ae610021649695c82cc42e621f496224a2744176e0c6d7e5c87fdba5730d0d5a548a3d4194656896b1860ae71f428b38fe5cc274c1a1ab4a912e4a42e58892ba3104b6ad9641946089b064d82a6c1816160b04858596c15d6085b0b19bbb44100216490598822c417ee08631875642e610026cd104ae682e617c2176d75a0602e62bee16370f6fa24e59e7215a10b06bad839e73eb410b96831b45b2a0abf559cb9ce78c22179b06058596c19b6db38dd9cc7c944efddb3984e987f0cfcfe9438d59cc7b942c1aa538c59cc357417b60c7b04038211c2dce2255569ca6b24121209990bfe88f4443921788d69cc357417b608070b7388955359216bd04cc8d2034a730ca3044d8326c1816160b0b2d87d6c13a6a8a97270858cb1273080104e9858357462f23975a085cb418da2d9532c5b83843dca15e554548328c11360c9b06058582c2e9617cb0b2d828ac3eb617590b19877657fc2086311f087604a94a326d36277c8e62b42cd08d91cc5c0c13061f030541b10e42edad7a10afb858dc3b7e09bf0bcf859e5987364510f0d8242c3c96160d5a4c650e62c660c130b32a9ba38873803905f088c7c2bee16370f6f876fc137e179f05ed991442fb60a1b55688302c101a0a8b50ac600e71db2080d77ec8267c11beead8f7ecc257413a6c1d90bee820cc3d6e1f0f0edfabe65974216790f88bb8642edea1110bed834ec1176157b057d8581c160e0c870b238331c10ce17670b0b8765c3cae971904e49913412160acb04e5826ac1002ef196e8c8302c2d1617cb0b0585d6414561dd90aec824942bca16e5069282a543bd20d65050085a7c113223cce0ecc200412baead90f4a826542b2a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8770fe7879e517ca08b54c44820353bc9cbe5e6f2b216317cbfde506177cf970bca1695041b85bdc2f9e1e795ef28277dfbcb0d0d43b26f796116a090d4ef2eb795dbcb09f3642c6b79613e6cde5b2288786c12161e4b5a4c75797690a258d050d8786da5ca0d1ac2f2c214dd68217037bb2820043c92095d0ae98560412d215690eb482da43cf2a7650417b2e85422217db045d855ec2c0e0c8706638219c2ece1d975472ba3942d9228d70faca93943e2217330aec87ccc3b4a0c2b054a8302ca001f2e5e5d087e6559c9d2e586058242c2e160a8b0f2582c2d4a91fce58bed855ec198e08670bb3ba39359cba1110bed855ec198e08670bb3ba39413e6b238d272c79242ba608e5054a9e32c1652177356127a39716328058d472e84442fb60d3b045d855ec15f60b0706438591c198e08670bb38585c3b2e1e575394a5c6516329f9952e07dd963f32d764dbb2e9d94105dd76584f9833656471e7658b9fb72634ecb08b54db271d9619221dd8c3b2c79e5bcb1fb658f3ca06a376cb1e4506a2823bb36cb080104ae87ffc10a609f304c1a85943cd209690ab4875a416d21f57066b87edc18ee09cf0ae785f3c1a5e172f0457832bc3d5e09af6cb2829a4151e1e79068682d8475e9d965c4b282a3c118a15ad0b3ca021312cb08890f3c834353b8a80790af28cc1342cb095d04e987ffdf8ca0aa30b5187a8c18661eb70adb87c3c191e15af0f9f82bfc2bfeda6505a7829a43cf20d0d5e6276996118a15ad1cc49000c2f36085b052d8302c1216170b040587a2c18960d0d602c7f19612ba09d30fffac194116e0ab7048782c3c155e093f047f82ffc2eba0add0be987f4c3dfec86504a7823142b5a1e7941087219614d21e790686bc31360cb8fa577d2afe9580ca0b3755d2701963ffe87a50f9baae937f4b1fff0f2fa1e9412bdefa58fff8303d0f4a160ec7d2c2224118a15ad0f3c834351e8a50ff2c28b9e630f4bc32569d2829a416ae0bb70ec7aae963cf28c58e5d2c2514168a61b16d128263ba74b1e490ae9b5a942f8a16250f128775c2fae1f77067b82f3c173e16df05c7be6942e5a096d06368317c2cbe1e790686a8c93f34bd9a5063cbe6e3b34bb6a5062f87ab43cf20d0d1f68a23a4b54a086f052282514168a1ec30b0f82bbc15320bb904438321c3bb617db0aed88c7c5101b6a58f3ca2963ad4b1679435282d5c176e1d8f462c61a97d54acaa506988255c11ee8c58f552c5f841aaeec58e552f4c95277292a50b7b8567d18b192a5fa5285ddc3b9e175f0686a72958892dd693b7e672962e5a096d06368217d464a0a5efa52c20042c928c59059885cc411620877068783435118ac44904b6831b417ee1ff77d92b1c95cc22094505a2875dc12eeff255d92ab713fe4b095d04bc859dc6fba0ca315468226c19360c0b0b05827ac15d65d7f1aaa8c3ab8e4b1f450bb0b4303f64b16c51e616ec97884282b8ed92c274c2c361e1b0b058242c15b6095b1878858cba64b09b704478337d18b1a3259b558328b864b15f70b1b8213c2b7e1df706178277c177e1f9f0f1b85e7c14d21e796092be495710a160d4504b3423f24b89254c9282915ee899925fd7c85cb42b8af25975a062496101ada590ad085715d682a6250b96bebe3824b1715044a8d8043b2e17db05edbd895f5f2172d118fb5ca3ec4b094505a288c7c1a3e8b390f77698963e8a094505a28347c3ddeda258f248574d184a0ced057682cdc181e0d2f0fef823fc15fe09f37e12a1aa42d7dfc25debc85f6c2eceac2542cc8593b584b0a690bb683173184bb74504f9a3d15e78a0a151d10829a412f61d7b0eed820ec110e1e074812857dc3b7e09bf041787b7d0b32084ec812c260def8a1fb70f5782a3c118a15ad05b08ddfc15320cd90facb1e65bc21f7c584aeb1f142fba1f0f05a782315ea89c7c5fde2b3d142f1dfbc5cde2a59c42b5a094ecde2eaf142b5acbc4d5e2e2f15978b0bb7665462f16118ac4c4f9e2c2005e18aadc50ac087abc105e09835ee2856b557f1bdc58547bb1e53b8b172d76b49fbf35b8bb2c50afb876fc3dbe91c50b96b1715de0a8159042771716c8a20a83050d8786c1a360c0b048585c2c1516089b0f2582c2dc3328ec4c8e2e2b14c8a20a83050d8346c1816170b044d82c2d1d8a08c51b18b2e431d8b084f591c82a958d8a17db05ed88c7d1671c6c58ae98331c3b2e0a9506b285d942cde17330f99a0ba3158ba3050462bdd13658b095d04e98260d698a17dd0b5187a8c3e1ebcc5efa28354c2f36085b17358302c1216166175c86d31704b2e8c50444823142b5ac4c5fc629d824e911f8c58400859241662173164e87a31799520bb7763ca23162e5a9a58f862c25743bba0bdd04dfaada4130696710b96856b5dad2094eefa2c5cb42b5a6efd6eb482d3b9e8b15ad5a5063d173ad21636fba2e02e4109db745845aaf5e42fb6157b0b0382c1c190e0cc70ecb8e8852a8a1f5959a2822bc3d5e09f359226cd1612ba09f360a2ac9142fba1eb70f87a8515d50a9e190bb782a641aca1f230f6182ee3ea8b40030bcd89a251c5195458f248574c154a0be9054ab8fe41aca0b65046c87b2414720c390514afa142d660d056d8894aa42b0da145f32282d3b828b095d0eee822dc121e248d044d87a6c1816170b04058292c2b169a9904a7b99162edaa0b905f0a06142e060aa505f482a55c7f20b5906b28ec0411b2be84d922c79242ba6a585049283054154a16a50f5287d643d9217330f9485ecd3c32f444c622c59b4145df445840082575d08a09690eb487d5c3f6e1f4f054c82ee43d86349b0f917a1174f0a818505db85e3c16ae16496fc2a82e43d1ede1167b48a3d43f22c841056477e162c92b239322887a3c1436de1167b48302c3f220ac90545b21034f0b08010b248231560b2d79941c29914569529585059885cc42cee89d16f088a3d42e5aed290fc8ac303070b080104ae826542b2a0c6f6f0882a6417721f910f6182fd449821f22cac2d91446c62cd08d2c2c7924152ae3f906b282d9411b2) (ReplayFast.packedGroup 6 0x807061385b9dbe21d8758b06baad330eb0c0106ae87ffc2ed21f69056b829dc179e0b2f0f9785abc3b5ec3b50b81a6ed413e6a7653228830bc3c36090b0f25b1ed42eda166d0b47b62142c5dc7b5dddabf6d42b8a95d4dddac2035052ab498cddac29153c22a765046282d14128a0a69061782b3c3d9e176d48da70ed613e6a7654f827f6d7eb6a0af3044a85fcc3be6a7650617b57559ec1f5b58429827cd4eca0c2f0f3cba2d5bd6aff3504bc8233d436a17035f5a82314168a09454f0882b3c3d9e91b585f09fee412b1a1b5c14a824359c1215a15a446fad62c1a8e18ef5ac29a52ba99eb5855ba1d93dd6b09794058885554ab18eb584bcb42d3ed6b080104ae87a54132a1595672c69ad63ade09510f88a78643fa209e57c0882a2bd56b0be51b9a8596c1ab60c0b0685830ac105690b57a0468ad7fe0a342d415060ad617c21e4efe5ac5f6c3b2ed5a0ee5ac7ffd4eca1ebef65ae73848efdacb585e2a6c83996b08537f9a632d63db60bdb061d9f86413b617db051d8225c3b2e1ee745206e2d612a2a8095108ab353d16b090d6af26a2d610021649059885cc41511b0b59ba885623a16bc2550b3b642d612a29e1904f282f9538a980b58692a3103fe6be5d50ad0bf755766a15d70bbb8273c133e159f05af8237d4eca179f0f3cb6b44101ac3d52d1d6ecd6100209f3719a856042f9ea7650417879e5b5a2080d142664cd617c20a8ef19ac257413a6f2350bee85a8c3d4608330f5b87c3c3e7e1f5d05e9a9d943b7e1e795f1ab6b44101a0be105a7a2c559b320a8b0b4587a2c1816160b048585f2c14560a6b040d8216d026ac135cf0c85dbb026b09390baca78d37c6b08c505f082d3b3c6b16490f2485d4c17c282a105a782f6c135a17db0abdae8d43d921f2941ea82b23746b08010fff8272417da2fcd1d7a82b041aa9f23584aeb30d43bba08b70487824fd4eca09bf0f3cb6b44101a248d0f4d8cf459b31cc35f01aac0d5906aa4350f6f879e41a1aa3d4d21ae9d95506a6451050d8302c15161e790b06ab963506bc0856192720d61002168153b2858db606b080104c0a9d942bede0358b3ca7f542d2a08370b7ba0a5417c21f8ecfeac20042c92d7d50b4087f841022a6055f8a75f561002164955ea82604166217315042b6b44118a0a895d42b4ca357abdad10406a8f559a126451050d8302c1516ae58d1eaeb2a412b9c3d5e1849914307ab1f2563b27f7563cd208d7043b8773c3f9e0aaf0ad7a9d9413e60c2f6aeac2f852bab82950b4779757a3aa1e69046b821dc3b9e1fcf0557856bd4eca09f30f3ca6224101ab1d5c14aa7793a3ab080104aebd3542b0209690eb487d5c3f6e09cf0be7822bc3d5ea76504f9820bdcc32080d0f3c8592413a69cd506058292c2cb61f11766a828ac2c56160b0b8585a2c19361f6b0fe887c8c3ca209f505e182b2416ea1ded0b19673561856ecd58f888576359abe5490fe1b40643c55f4d5ddaaa1d543cf209f367aabbd554eca09bf0b1b857dc3b7e179f746ac5835190a6451050d8346c1816170b054582c2c6c62ae58e06ac7cac2f56175b0f258256c2e56ace8f7aacb6b59e8a1edee7aaf5d545b5a178f465087b7baeaba76504df876fc109ef76543d261d562d2aa76504ef6ed56116ae395662aa0d542d2a08370b7b8567c127e1f3f0537829e4121a09f3512a60d562c9209d30f3c827cd0aaa082505128267c16be08df0ec7bad04c8a2161b0b05824ad016185558b248257413a6de5505a1822dc121e1d6f730c82034491a089b04a8bb864181617110525878ad07620ac8ef2ac20058caa16810f5ba0504c8a21583050d8302c11160a8b0486a73638cab080104aeba95574ab1e9504ca8565568b1ea55fdca87e65cc32080d692a833658309d255d12a87a3daecaeb40d12afbd856931c25584a8a786413ca0be50ff2a7156615a6a14f62ac2435ed32fe84e62ac20042c9209f30462be1542d021fe10408822dc3d6e8094fc2ac79e510aa16950b7b8567c127e1f3f414a621561002095d59caafe543d2a09950aca858fc1a0208dd60826fe5612ba09d35bcca1e541686090f0eb782434491a1e9b0b85baa65162a158b6acc61e57b72afb958bb7aee56121a9e18edcad914414360c0b044da0a542cee090d14566ce56133e0b5f046fad653c72b093962ca8575c133e159f05af8237c13e6cd950f3cad6539b2b1d8f75a085c0de5c9b5958462ade652fa26451146885eab8b2b08010b24bca5413020b310b9887cc43e9216f7048787c3c2e02941504f982edd4e2a08c55bcc85c0c3e06645150888286c2c361e790bed8302c2c16fa850bd587b2c3d560bab04d685ab42ca6089905fb87fdc81521d7706b2bcb23e52bdc950b4a820dc127e1f3f04f9af255052b1e790486a1663792bc8150fc77725612ba09d3444a857743bba0943045b827cc3cf2a495640a8253b492be619040687c8d162a089b0f4d8302c2e16080b644ac562d35318895840085925282ac515778ab82562d021fe10408a02563cf2ff158486afc5769521fd14f2c99143de2b87150bc7827cc3cf2a715730c82035974acde5782c69c563e8a1583782c61c563cf2160d040082575862a1e9504ca856551cb18b1585258792c1816090b05458782c6c62cd98e18ac25750332f6997a4287c45d50a929959cc87c8c6c6215c30f05830f41216a7690f92991338a2b08010f248257413a617dd0b5187a8c2b461eb70b6e82d3c13e608c55bcc85c0c2b06e6195088820342fb6157b0b038321c198e1e79066c87d643e22ea85494c87c8c3d86c2150bd28359411ca1f650b4f87b25c30209c9068e99135182a090b06058272c1356cc14e10ac2a543f7209250fc8877643fa21759106482a2b982bd9113e60630561516179b66cca59642ea5941584ae82225d6828fe50b8187d742dbacba104f98560d9fca8038e40ac25751fca1ddd05ee82abc127e0bff0429bad0413e6a7650b818560c137e818565d0b3f97f9caa110c7f2c5745cfca09b70447826bdcec9e7e5f9f2879a411ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edf7c16668b61002095d0fffb10b42b021e6904b482da419ae0c770ae785f3c1a5e172f0657826bd879a166d0b9682db4145e09f304628a8fd010a0ccf058aae0b3885bcf050b068d263f05b3ed17afa6e0b63e2aad8d1d10660b6186e8fccf416c200412bad02d04b4875a4121a3af4e816c200412baa09104ca85655ce09802d8ab6bd73505420bdb7e5aa32d3df9b0be10bdb6bf363b2e8d8d05cb63f362fc20d5705eb82adc2b6ea7ccf3e6c312d3909a7cd8b3cb1f362c1afbccc3e6c27cdde09fbcdfdb2bd7d3779bc3cd0ad0827cd410a08c5799472f363ffe09ff0eff87dfdeb9a1ebec9e6c25e42c1a9e1905b770f37eb9a0aa304db8223c135e0cdf0b9f82ffc3cf2c4756fa67d7362c9209d30fffa7135039a17c50412828942bae0bd7047b8273c133e095f05af8237c2cf2ff750429827cddd6ab5954e868763b039b095d0fffa2b342fba1fdd0f5b856dc3e1e0c8f056f857fc2cf21f995ca685f6c3b2e36010606bab35596a9acdc77a82d3bd59b09f3477aac634169d8acd84ae8274c3ffef8cd0eee82f74168608b7055b8243c161e1f5f0bae87bfc3cf2085304f9b53354e2ae4ccea66c29a57eea094ef266e3bd4121a094f5efaaf633f19b09f35c66ee9342cf2f0cd0bf08355c19ae0c376fa67c3363ffe8a4d60668583c2e5e0c3f6fa670337de9a0d31063b87bddbe9b82950486b2f93de9b080104aeb1935feeac34d0ab4b9d342e2ae618f3a6f32d4148afb4d0ae282a3bf69b08890f6282b15729ab9290beda34842af617670ecb890448efe165d5f26956fb869b080104aea79343d2a15950ecab98642b8a1ec5052285c542f1e16ef5c9482435729a17db23bfb65342bbdb94d85edb8933b29b09d30f31821c57e420a4d067582bac1816160b04758596c3f364ffd0b19821cc2ea5be4d8f249dc442ba59e4d84008592523ea0b310b98b9e85996a0a456b7a857157252fa84e326c7ddc2b9efa4d8ecfbd7d3749b0c790fcc825e5149ad24d0486a3ad3149b08010b2482a05c129d24de126aee543e9de24d861385b9dbbe9c24d84008257574aadc4cde26c2315b109dc4dc14aadbd3389b0c010f24820352f1a0d31065882ac42d620957063b823dc3dee0b0f0647879e5d16aa84d612a879db509b09790f88b0c542f6e15c5042487eec14f609db041d85e1c19ce0c076ce0b6c45bb1a0b5905bb855dc15d216454910b4fd32f1b08530b3c8592413a61fff72c685f14104a0a250aeb82f5c2eee09cf04cf8257c13e6eeb55ec68763d672aea99453aa02c37b1b0a694e86776361aba0b593d018bb535b1b157b0ebda36362fb6083b0b738f8fdb622443ef2c6c25743ffee18d0bee87f743d6e15b70f8782b7c2bfe09f358c6b3bd4169db18d8534a743412f2c134f0c6c200412ba1fff7686825a42ad21d6905b487d5c19ae1fb70ae785cbc115e09f35c5a87d3c12f28a754e8682a3c118ab28d066787b15cbaa8e751b00899d5b621b28d8b24a0c35fe6a0ac50b67afc35611a08650632b22342c161fab72468596c16b60c0b0b8587cac12966440f246c274c2c660c631aad87cac19560c0b04858292c11b69530e446c274c11561e5b50546c236102a17ab0fd58302c2c167cc11847822ad4a19bf0d8b248274c2dca0b250b92b6c343d5609ab0b058242c2c961e5b0b6d82b242c660bc3050999693b61b164904e988eb43e0a0ac905098fbc3e61b0ca3044d8326c1816160b3e60822ac8421830d8b8aa39d42e060d252775674362b8ac50cf686c20042c92e3f5728685a043fc20811045bafc53ca1bf6b56086694363b625490e286f97546c0209970acb8765c2f2e09db0eed85f6c14761fbb0bfd877ec17b616e705bdb7623821b095d04e987ffdb81a0b43048787d7c2eba1eff04f9afdd57bea094f053485715cbaa360160a4bdbe4132e15970ecb85e5c9ee609db0eed85f6c1476c4490fdd85fec3bf60bdb0b7382dec2e069d88ee06c20042c921fff7afa82cc42e621f310fbb8583c13e68eb577fa82edc118afa85600682c54158a75115bcc875dcc8a21e53050db02a4181616e50f9593a43801bbff5453aa78642cedbff5dbcc85c0d1ceadb94f7fac222414d215c572eabb844132e15970ecb82e5c2f2e09db0eed85f6c10760a3b0fdd85fec3bf60bdb0b73935a416f6b5f4e9fac7c459ed2a498f1fac5f841aae0c37055b827cd63a9bdf584bca9ad3bbebdb11723a831d41a2ab151056a937fbebebc47548fa6d7d7b62282a16a428356416b2443f5bcc82ba4c8a20a1b0f0d8302c12160c2b044d87f2d769280b504c7647d7edeaef0532288286c1a360c0b0b8582a2c161636310b06af2a39deb1f99477aebdd59ee9f6f58fccadbd6121ac6f4eb7aeebd56f32ecb50b81b51d38deb1f1167b4b22654931baf584e9829142b8aff110f62ade64189eb92904c7991443cc60a1b0f0d8302c1216179b0bad8256c2ea6bf111b876b3d618020d5d0fff82e542f2a0b9f041f828fc13bec475607a87e3c14d20be10ae282435e1eaccb54f0cb7643e1eb360104cb8276c3f8e1fb50b81b216381eb1f99762ab3dd3feeb0b154fba6fdd6121aba75124667dd63e2a9ad17e3a6bdd613e6bb94e7bac2315aeea093f0f9faf1d3aeeb095d04e9ad9d42d461ea30ad1820cc15be0aff0b6e85dbc12f2f37504f9b35d3e6eb15a1415082f6c3cf217db0abd8765c74423601665a82b14121a169f70bab36639aeb8a755bcc85c0c121a1e79473a82b142d3ee17566cc8d8c418c21da104058282c565a0c0b0b0585e6c3d5617530644902a3c2eb0a8b0b458302c2c1616cb0be585aac145617594e3a85b9448d98e75e65ab10854221b67584ae8274d84ea09430f3c827cc121a1f235d3ac226c3d360c0b0b858202c1496c894c53ac2c547442157b0beda49d617b616e76d88b044384eb1679623aa0a53f8eb0c954e706f1d63cf2090d62cc671d6110ad8410f826b1d610e20d257642631d62fe209131af06d1d61a1a81a8ea3ac5f6c17b6e4758600a11d41ab9c4758ff2b61d308eb) (ReplayFast.packedGroup 6 0x9d5d8fff85cdc141e1f7f0b7fad573eabb9eb5752e6d577f2ba0b370607834bc3fbe08ff057fb1f33f2bb080164ae856043f6e17cf0f57aea7392bb095d04e9ba9742fba16a30f5187adc3e1e1f3f5f2ea9d943b7dbe5d845a827cd74ba172d0bb6821b494a20b4f05bf823142ea6179b052d8302c2e16080b73e66e977879a1f9905f0a6b33d4bb08014fce832042d021dd7041b822dd433a17036fce858dd10bae85d0ff982db5879a15a10ee2a00b417c282a147cc824dc16aecd11069b8e78413ae0cad0f45879142fe2b0b4f42ec27cd363aae2d05ab62176101a0923602ea6c7416ae176d05f0ae33380bb1ff305b6ae3343b8aa2b4efcec2835a6d19f9d84aebee743bba090f049fb9e74129ea7655716826fbcf3ba76504dfaa27416dacef4fdceeae74116ab0355a3ab716412b9ab9d8400859256b3a0981059885cc42dee15f750ceb7674176e176d5042b0f33bb3b08c56fb085e2c3d12172d61e6856855169b59dcace85a55ebe9959de8cea16743dbef5f4e2cee8a141029859dfafa8200412ba1e950acaa2675af4209f3597662677879a15a10486adc83a33b080104aeae955433b1fff644eb5a741a620957063b8783c2e1e8e9d674eff7943bed8e9d845ab4275f10aef04eb4ec7ffd253a1fb70be7834bc2e5e0caf5d4ee9d94105e8a9d05b685db5513a0a8ec54ef0f3410a609f34d8ea4cd3253bfc9d065b8343d193afde50adf7f2763ffeec9d0f9b8583d1139ec9dfa4e82cdc181ec7ccc64ec22d5ebe9f49d840085925d13a0b310b9885bdc13e6a765581aaef342e5a176d6fc47a277e8b2c7ccd44ec27cd3639c89d866ba3f33113bcf0553b2bd7d3613b9b1d484e74277b15ae4acc84ec7ffc3f32d8ad61e6b92b43c9e15c50eb6829b562da1fbf04bf825e42adeed2d32288286c3c360c0b048585eac2eb61e4b04adb22b3363b08890462acc74166e0d2f047fbd7d3663b095d518e82f74116ebf74d18ec200412ba1fff7576825a42ad21d6905b487d5c2b9e17cf0b97826bc105eba1d7f0e85cb410da166d0f17828bc547e0ccf0f62bc4742b42b82d40427c4766efefbed04bc85b3d7af217db0abd8e88597f1fe1de1e68568505420bdb0486aac142fb6157b0ecb8e8846c02bb350f6282b14199e16cf5f86bcc33743b158375f6b1075a43a172d0436859b43c5ee1ed051774877879a82a105ed8243523da17db04bc855ec3b2e3a211b00aecd4158a16cf5d90afc35611a0c6564468ad45c919c41d866787b1523da0979500e878bc10dac3cd415082f6c2fb6157b0ecb8e8846c02bb34d00ec5ab5b7da82a10f6d8576c17b609db0eed85f6c120e1f470443855ec2c0e1d971d108d805f7da98ad0b677efb62fe20913471076fb7879a93ed46227afb62b42c3cd0b96821b42cda1e2f0517a4fb62c9209d370f68333c3d8ae12d78f685fc4122640a90b5587aac2b560c0b0b0585c2c2f16179b0b258796c3bd61e890ba982ec43b1a08630564857343e3a1632f8f6c5b3d23da09796976647b7465a1f4ef0f6c592413a6dd2d04388798c3e5608ab05558302c2c16170b05258596c3f161f9b0f7587a242ea615f1060987b34159216330af683133d5db08010b24a0a543fc208117f8a6cbb79e0a8294e976c5835184992ede1e685cb579da17c50eeb87dddf499bced8400859243ffe84ed04c082cc42e6208c90b079c3fc176eb82d04bb83515f50984ed8b248274c3ffebf6d0fe2820942bae099f04af8763d705a166d0436833bc10be0a5f06a2a8a1466d9bf6d8fffb6db43e6e0c3f0f27823150f9ad8853228a22a414360d1b060585c2c1516178b0585a5213b6db08015c168e88514ea166d0436879ec2af609db0bed85fec2dcebd796d88835641232f96d5db2a35b42d0209f35cb6635b613e6080104aebc5b4132a1d95063782f7d2e5a1e1efcb6c2d5dc959b96dddb2bc5b4126e0d370b6b87b5d58ea09d6f8b6d56fd0f99b16df336a69b522db1fff4a36b0f342e5a176d0eb6829b43e6e160f04af8357c3f7e097f04f9833659b5a08f96536799b62ba61fff0499826dc111e0cdf7256877fb34db0cb7068785d7debe9ca6d8fffa51b5879a172d0bb6875b414da1f370b078257c1abe1fbf04bf827cd775a0945044faf5e42fb616070643b11b328db0b3706078797debe9c46d8fffb0f342eda0a6d0f9b8583c12be097f04f9833643eb2cc396a5682a641acade1105dc87e443d8608010b24858341146cf695d189c1941136091105888302c3b020ac90475858d42e3a5518ddd6f8c142e06645105418286c3c360c0b04858232c185617ab0bad8792c3f96095b645685d6520321e23748885b95fe59cdad8b248274c3ffe0bef05a28798c1a4adcad0ab7a49d42fb608bb0b038321c3eb2e6ad6308888fc2f361f9b06058582c4efe0d2b0b2d822ac2f4abae1044f9b244153209f905dc829c43d860ac93f3f879942c65e6ad840087ffc2e066451050d8346c1816170b0f9585e6c161687690ba9876043fc609130fe08227c1acade1165428574415a1dcadf39c9914414361e1b048d8302c12160d0b606a752b63ffeed2d0ab7792b7715a176d7c56b8cb58799f8ad8b4abdcb3715b178f7afa762b7d15af5f4cc56c58356489e8ad85f085e3b515b0be106a7722b62c9209d3470c8788dfe5a16e50b32829942c6637d105647fcb62c9209d3040a87c94114a0ac90b1987c75b649f72d851b827dc117ed12ccb96c7e942fe2cf9904f5857ac3bd60c0b0b0585c2c2f1617ab0595856ac3d1208156220a31d3265b160d145678cb63fbef5f4d196c200412ba15690eb4827cd3a59dd2d8f31b51033a5b160d566a7b4b72c5af52d0657878fdf059f52dc716822d5025aa52d0fe7a61d34a5b080104ae87ffddbca169504ca856543fbe0c3f0bc785db5879a15a17382744b759ea176d0fc7784b6112aafcd1b00704b63ffe82b4c096c7ffc3cd217cf069785cbc151eae2d8bb682f8587998e2d8400b58b42b02b764eb16f3c15f059962df4168568416c20c610ed0a68b4105e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fff441e8255c3dee1e0f05878323d9d3a176d0b36821b42f6e17f70407823142cf2a19d32288346cd07e3c4cc41eec0f419fecb5cd81ec7ffd807a0a3f069f822fdceb9c03d8fffa27753fba0aa373ae857fb3fbb1fff6aee87bfc3bfe1f37061f87ffc3f32b5dd0f5fa4f75bbba0c7904bca86742adeb3dd0ff29914414360c0b044da4cb367bb085304f9ac27327bb1fff0522857143b8a1e4f04f9859e56639dddd8429827cc2cf21fff4d8e8793d825a916cdaeec22d5b969d5ddf7aea5d7533baa7650b3cad574177e174f05b6aa27333bb176d53b2826fc2cf2b59cc4eec7ffc3c860cb70f1f85ffc13fe1e7950ceabb741a9efde50adf859b5789a0c7ed76ec5db4130615bec76ec35755eba92dd065e82af43c8616b70b87878fc2ffeb35d06a7879e588eae8b50ae2bf7942b7ea8ad49e6ac5b325bba2dd0597b2d7345bbfcdd616ec7f3c2b5ef35cfe6ec3005a9ba0c410f7b82c3c191eb35d7ef2877dddf9ac3ccea6ec7ffdd1ba15ff061f828fc3ffea76565e687afd66bac12cf46eec375debae75d055182ffd4f99b0dd861b82adc2b6e1db74fae879e41112df5d684e878dbbebb0d0d7aae67d774eba1756f7aec5cfdceb9af5d8fff85f8412ae08d70f9b832dd2ebb09b773aec79e56ab9a75d8fffacd74186e1ef70fe787f7c187e1e3f0b9fa2d7396bb1e794eae62d763cf29f9cf9aec59e5fab9b35d8b3c87ffdfabae8d50f2182adc161ebd5cfeaec2abd30e9bd5d85ffb9e743dfd) (ReplayFast.packedGroup 2 0x99f0acf8797c12be0b5f0baf8237c19be913d53b285e7b227b08b557168763dbc7a09f35b1e991458c79de3d858a87c547442157b0f3c85f6dbe0a92ecdb1ec286c181617ab0462879e44ed9c63dd51e85cb5879a0be10f3c8243516521d8ed51ef11242eda166d04368763c10be0a5f0462879e58b39c23dc76e85cb5b87a08d7616e770f7305a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e69066b831dc139e172f0657826bdceb9e33d8b2487ffd9a7a0d3104648355c10ee160f06878223dceb9cd3d8b248274c3ffec23d0be287f14104a15d705eb823dc3b9e) (ReplayFast.packedGroup 0 0x7ffdc67a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 77, 79, 90, 108, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h77, h79, h90, h108, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b38 b39 b45 b54 b56 b60 b84 b96 b103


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
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
