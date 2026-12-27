import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(48,true,true),(19,false,false),(55,true,false),(31,true,true),(35,true,true),(47,true,true),(35,false,false),(51,true,false),(51,false,true),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(19,false,false),(55,true,false),(31,true,true),(35,true,true),(47,true,true),(35,false,false),(51,true,false),(51,false,true),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  (∀ z ∈ ([(25,true,true),(48,true,true),(19,false,false),(55,true,false),(31,true,true),(35,true,true),(47,true,true),(35,false,false),(51,true,false),(51,false,true),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(25,true,false),(48,true,true),(19,false,false),(55,true,false),(31,true,true),(35,true,true),(47,true,true),(35,false,false),(51,true,false),(51,false,true),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 25840603750407)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))) (.fork (leaf 30238650327047) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894341157))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 26940786663461)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 26940786663433) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (leaf 130304812884139) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135801968418967)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289))) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393151111) (leaf 127008023044231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 44535120453701)) (.fork (leaf 44535120453641) (.fork (leaf 48933166964745) (leaf 44535120437257)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (.fork (leaf 130306960629957) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 134704470319253)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 53332287234073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 136905372803303))) (.fork (leaf 136905372803301) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 149916247450678124873384112) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 17114816755))) (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4276489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4292895) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))))) (.fork (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473223) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4506021))) (.fork (leaf 4407719) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522453))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4473303)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4555249) (.fork (leaf 4440565) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))))) (.fork (.fork (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37850546188)))) (.fork (.fork (leaf 38387613732) (.fork (leaf 38924746820) (leaf 39058980934))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 5046837)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374525) (.fork (leaf 5374599) (leaf 5456529))))) (.fork (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702213))) (.fork (leaf 46847615557) (.fork (leaf 47518786119) (leaf 47653020231)))) (.fork (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 49129595467))) (.fork (leaf 49263829579) (.fork (leaf 49935000141) (leaf 6021709)))))) (.fork (.fork (.fork (.fork (leaf 6177513) (leaf 6259443)) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233)))) (.fork (.fork (leaf 6431319) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 6669093) (.fork (leaf 6595163) (leaf 6677085))))) (.fork (.fork (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 1275125763))) (.fork (leaf 4496351235) (.fork (leaf 9866092675) (leaf 13087334531)))) (.fork (.fork (leaf 1089541) (.fork (leaf 108311358775427) (leaf 112711552835717))) (.fork (leaf 1171471) (.fork (leaf 97316511015053) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 47830836371463)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 6107144219) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 33537051025429) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125906229436549) (.fork (leaf 31338833174565) (leaf 31338833174537)))) (.fork (.fork (leaf 31338833158153) (.fork (leaf 33538124898341) (leaf 34637770711055))) (.fork (leaf 132504104607919) (.fork (leaf 92487031319405306755432466) (leaf 103915996995733)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 131781917195878797998850196) (leaf 65425170161703))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 105015642841239) (leaf 135802505322675)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 106115288719541) (.fork (leaf 95509714816837451367415836) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (leaf 127007486173319) (.fork (leaf 48933703852041) (leaf 121509793849485)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131406606491791) (leaf 141453323896930263275028628))) (.fork (leaf 52232641470487) (.fork (leaf 65426780905495) (leaf 122609976631447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116164759) (leaf 142057860602720521998090390)) (.fork (leaf 138003407855771) (.fork (leaf 139103053717709) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 7181475939))) (.fork (leaf 6778806339) (.fork (leaf 6913024067) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 6644326435) (.fork (leaf 139104127590605) (leaf 148707174052606756505026732))) (.fork (leaf 140203773452495) (.fork (leaf 149311710749391465442230446) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 136905641205941) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8523833459) (.fork (leaf 139105067245805) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 4227333))) (.fork (leaf 4260103) (.fork (leaf 4292879) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4292925) (.fork (leaf 4227445) (leaf 4276597))) (.fork (leaf 4325755) (.fork (leaf 4424069) (leaf 4505989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505991) (leaf 4522395)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4456871) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4522419) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (.fork (leaf 4522423) (leaf 4424133))) (.fork (leaf 4473301) (.fork (leaf 4456927) (leaf 4506083)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4456943) (leaf 4506097))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 98967321215016) (leaf 98967589650476)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 14698332214) (leaf 12214755382))) (.fork (leaf 1925307) (.fork (leaf 117661435084876) (leaf 98))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scStep1C 5 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scStep1C 9 (by decide))⟩⟩, ⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 18 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7a703a740d3a1a9c0a9d014ec3938193a049d044e004ee1f1c0f1d038e86c702c76031c1d1d068e8147064778247004743c3a0e1c061d0d0ec1438043a1c1d060e020ee081c001d0ff683fb01fb61bec0bed01f6877b037b7c0bd833da09ed00f60f7683bb606ec1aed057680bb073b706760276863b411d801db0fb607b681db436d816dbc06d83ada0d6d02b60cb6825b6016c1e6d0736819b069b705360136871b418d808db0436003687eb41f580f5bf0dd605d680eb43b581b5a05ad866b026b4035a1eac0eadc0d58355a0aad01560e56c1958095a18ad04560056f0f96079681cb43658165a032d874b034b40a5a192c092dc02583c5a0e2d03160d16c1458045a1c2d06160216f820b000b43f9a0fcc07cd0de6c1798079a1dcd06e602e6e19cc09cd00e687b303b3606cc1acd056680b307337833301334319a08cc00cd0fa6c1e980e9a1b4d05a601a6e1d4c0d4d02a6865302536014c1e4d0726819306937f05260126871341898089a084d801307e341f1a078c1b8dc1718071a1d8d06c602c6c3318131a018d0f460746f03460d4682a340518391a0c8d812302234011a1f0c0f0dc0e18361a0b0d01860e86c1a180a1a190d04860086f8783038340c1a1a0c0a0d0106c3818181a040d04060006e1ff40ff503fa86fd02fd603f41df506fa817d067d7827d007d43dea0ef406f50d7ac15e805ea1cf5067a027ae18f408f5007a87dd03dd607741b7505ba80dd075d7e0d7405750cba825d005d43ceb073a033a869d414e804eb871d031d408ea0874007587ed03ed40f6a1bb40bb5e03b41db506da816d066d4136b00da0f5a83ad40d68356b82ad00ad4396a0cb404b5862d022d4016a1f340f35f039a0d9a82cd406683a6a0d35814d064d4126a01341e35c1c680c6a1a35051a011ac3868186a0435041a001af0fea07ea81f5437a817ab01ea0eea837540ba833ab8275007543daa0ed406d586b502b5405aa1cd40cd5fe04d418d5046a803507d541eab03aa0daa82d5406a83aab83550155432aa095401558795039540caa1a540a55e02541c55062a81150215400ab0fca07ca81e543728172b80e5076541b2a059419958265006543d2a0e940695f0d4a054a80a543928192a04958225002543e2a0f140715c3628162a03150e8a068ac0a28322a0915008a0f0af070a030a868541428042a1c15830501054102a00141fe5c1fc80fca1be505f201f2c3bc81bca05e50cf204f2fc03c83dca0ee503720d7282b9602e41ce506728139063970472007287d941ec80ecb0db205b280d943ac81acbc0ac832ca096500b20f328399606641a650532809907197063202328219400c83f4b07d203d286e941748074be1da40da502d2866902694034b0f52075281a943548154b80a907294194a04a408a5802907c941e4a07241b25e0b2403250e92834901494324b04920092878941c480c4b868902894044a1c240c25810902094004a1fc40fc5fc0f88378a0bc501e20ee28371605c419c504e2807107b170762036286b141588058b0e620662813143188118bc01883e8a0f4503a20da282d1603441d4506a281510651704a200a2879141c880c8b0d220522809143888188be04440845002287e103e140f0b0dc205c280e143b081b0b816106614130a01841e8583a101a14350a0a840285e1c840c8502428221002143e0b0782038286c141608060b8741034140a0a190409058041078141c0a06041a05f828100814380a0c0404050402c00083ff20ff903fc0dfce0bf803f90efc837e017e619f809f900fc87be03be781be06be415f202f81cf9067cc09f031f208f9007c0fbce0f7807790dbc82de00de61d780d7902bc865e025e7c02f03cf20e79033c0d3c829e602781c79063c811e021e7003c0fdc83ee40f70377305dc01dc876e41b700b73c3370137201b90f5c075cc0d7035720ab9015c0e5ce0cb804b90c5c822e002e61f380f39039c86ce02ce7fc06703a720d39029c0c9c824e601381e39071c818e068e7051c011c870e418700873041c001c87f641fb00fb3c37b017b203d90eec06ec8176619d809d900ec87b603b67036c0d6c82b6405b039b3066c026c8636411b001b3e1f580f5903ac86d602d6406b30eac06ac8156432b012b38056079641cb206581a5982960096438b20c580459e085800590fcc83e601e64373305cc01cc876641b300b3386660266403321e980e9981a606a64153202981c99f832601264113200981f19078cc0e3036320b19018c0e8ce0d1805190c8c8246004661e180e19030c868602867808607064183204180819000cc3fd01fd207e90df405f4e03e81de906f4817a067a609e801e90f7483ba01ba7c35d015d202e90e740674813a618e808e9007487da03da703b40db482da406d03ad306b402b4865a412d002d3c3cd01cd206690d340534809a61c680c690234821a001a70fd407d481ea43750175301d40ed4836a40b503353f826a006a43d520ea806a90d54c155005521ca906540254e08a800a90f9483ca01ca61b280b290194874a034a7814a064a4125201281e290714c0c5034520a2901140e14e0c2804290414800a07f260fc807c90de482f200f27c3b901b9205c90ce404e4807261ec80ec9036486b202b2701640e6483324099031930464006487d241e900e93c3690169203490ea406a4815261948094900a487920392703240d248292404903893062402248212400903f13f07c403c486e24171007121d89836201624331209880189c3d101d1206890d440544c051039120c8902440444f00440f8483c240e1036120b0980c2074241a1205081909c121002121e0907040304c3410141202090e040604f81020202400121ff00ff103f8c37e017e203f10ef806f8e05f019f104f8807c07bc60ef006f10d7882bc00bc7873c033c409e218f008f1803c07dc41ee207701b71c16e006e21d7106b802b8c32e012e201710f380738ff03380d38829c404e038e20c71811c021c400e21fb00fb1c0f6037620bb101d80ed8c1b600b6219b104d800d8f0f58075881ac43560156202b1872c032c4096218b008b1c01603e620f3103980d98c166006621d3106980298f864c024c402621e300e310318c3460146202310e180618e04300831001887f403f4607d01bd105e880f40774783740174433a209d001d10f68c1da00da21ad105680168e1cd00cd1026886340234600d01f5107a881d406d47e0b5003510ea883540154432a304a800a8879441ca00ca386940294404a21c500c5181140214400a21f900f91e07901b9105c880e4076441b2302c80cc88264403203d2383a401a4435220a900291872403244092208900091f0f88078881c443620162203118744034440a2219100911c02203c220e1103080d08c142004221c1106080208f0408000887f841fc00fc21be182f800f843bc20de005e1c33c013c201e10f700770c0dc035c20ae101700e70fe0ce004e10c708238003843ec307b003b086d8416c006c38758035840ac2196009618058079841cc206601a61e0a6002610e3083180118410c300300fd083e840f40374382e800e843b420da005a186680268403421ea00ea1f03500d5082a84054039420ca181280228401421f200f21c0e4036420b2101900e90c1a400a42192104900090f0f10071081884344014420221870803084084208200021c3f801f8207c10de005e0c07803b820dc102e00ce0fc138003821ec10760036086b060ac002c10e608330013070c600460803043e801e8303a00da082d0406803a83c1a800a82194104a000a0879060e4006410d208290009070e20062081104108000830fc007c081e0437001703e03801d8106c0816006604130300c00f4083a040d00350382a000a0439020c8004818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26c99d848281a7593080105b8821c43f62175104688b5226993162d0fbe88e42719317530ef94a326100a08189864c7e14184920c98482820227e93330906394bd261a9a3171040449d263e7216d89da4c24a43dd12b49840082dc43ea20b5116a4c5a042c62080892a4cba2415c5394986a687f8a529308010f648c922429315ad04ba835d43d3a17d104214e9261a060a050ff14c926100216c90fb48255a58930ae3060e8b7443d0d384984f582cea50930c350faa4c1262d46169b05438b64415c6089b04a28ae262dd60d3b055248e2613d615ba9ec4c205475112d898bb882f442ce216b10f0483044431308cd0ac44fa263c8a1e089744c7824130e1deb0acd4ea2614d20b7d11844ca262b7a0ae29144c35c412e21dd117304d2262ed60aeb0fb585bac2e36099b16c84fc262bb61fdb0f6c856e24e131e4304314ec263ed60cda9584c7dac3fb5330986a9822ca46131ea104ac87fac2dd616da9284c2cf43c0a0a189484c200416e20851047382b9c185224089304c30a43c1d3a099f3887c3a54130c2904074c826100a1fd89104c2a8c2bba0bdd0eca82fba4813080105b887e4418a21ee705738579c4da20805133887f6257e317710b5182b8c3c461f830489833343c1216b10b38821d418193ef18bb587dac424136f1860085dc412e20d710b58826c43c1209d10b204d3c63bd20c589278c5eac10c538f1843588a4251e30ad104444c3c614460ae29078c30b42da93f718fb5827ea5ee315fb0efd833ac2dd617bb055d8265413a93d71857185df413f9357186a985eac452139718ade8244a52e3164918b8c7e1410c521718614833da7ce30c290f7b4b9c62ee209890552499c617e60d530af94a9c616e20aa30fa98234c1566086b04048218c180a0d851038c254c3ea60d5304698282c10d62d3095d8c30043cb208a1052c4f6c63e521fbd0fb285f024b630c7305398354c2ea61ef30ef985b64107136b186128354c14153ab18502830925563084b0be5824d479630d6d04f289f0269631ea90f428fcc2716315ad0b8c83264133a0ca89f98c201418521f691398c31cc2ce60d53046985eac3c162d319148830926a631df30ba9829ca72630c010b518214c14a60ae3054387a1c130e1f6b0b75877ac2e360aeb0acd8ce42686316eb044d490c619ce0b77047b825dc1aae3fd18ad68331c2cee16f7057b827dc67a30add066e8d78418392dd18b75877ea6ba30ad70411858da73a30cf90afb4a746658209fa98e8c21e43d0a0c249f68c35cc19e635509b68c234c2de526d18f5487a1411712ad18ade82214193122d18f5685f34135a25110f56493462f0a17989c68c30041ae2097104e887ac42c812f51860085c1c190e1f6b0ef585dac2d360a9b19c84b54667c23a109aa8c27a4133125518ae18564a72a3169b1c888c5463ed609b110904f94616e20aa30b028781470213a518b028309254a317530fb94c94616e20aa30b7c87be4184934518b14835b248a30c8711508b68250a315ad0b5185af4137a0c1d0571830b453213b918be68202257230ccd04894ce4667c2261091c8c770c2b253d918f05830925b2333e11f904d64616e2369105514e6463ed60bba94c8c308c12fa159290c8c24143fc53e918400876941a6936918f268253470213a91867582e6c2b1132918ff082e4245230aa305c985e4c10c53491855187eb410da08629448c30a41071309185b8821c43f620b090fc4820224e230b71055185f34179a2311840485d3410c52d11856e833741839251185e68f04272230c010b4d8266c3ed616eb0b8d82bac4c230d711d08c2f442c812a118fb585a6a64231dcd0ae68f04616e20aa305a68353470230809043187acc3da60c6a9ff0c57843c112fe186a98df8611160b1493f0c7b4414713be184f18af862e26086299f0c5dc412e20d7106588b0826bc30c010bb8827ec3bf60bfb0fb585bac3bd6171b04cd857ac12e20d710ee882f443c120cb10b20493862b8216409c70c7b8c3e7928e185b882a8c11160a8b06a98234c116617ab0ee58a584135a1ead16b0c25343c9a2561840487f3410c5296185b887d24119208089f30c2f3410c52e618b58878226cc3164d04d6876545d8215ca9930c218c44c30d530bd54f1862d162c618569876aa68c31e4b0ba98572a70c30c8b0ba98792a60c30c010bb882a1c3d0e09870fb585bac3bd6171b05758566c6d412da1860085dc42e0e0c870fb5877ac2ed6169b054d8da8612e20d710b2085ac47c4132a18fb582a1a45431deb04d88820259430d450b1685d22494316a304c18284c3ee930a1861288286170a08089f90c30042ee2097106b885ac43ba20bd11190c78242c82099b1a90c5bac15d5252185438d8843ed616b11090c5c6c12e13e2184e8878225c4317c3060e4d8862ee20a8704c387dac3bd6171b0acd8bf0258431dd10f044d0862ee20a070f0387dac2dd6169b044d8bf063c121dd106b849f0615460d4b0bd587bd4478315cd04314f7062ea61e4b0eda4d70618020d2d0f90826c419620aa10496877525d8317530bc54db06700226c185438f104498232c18fb585c6a458315ad0b5185af4137a3e009260c30042ee20a8704c387dac3bd6081b0acd8764417221f2112c04cd061802090710c0877ac3e4225418f0d8764272830c010bb88281c3c0e09070fb585bac3bd6176b0b4d8226c3c363b809e20c30042ee20a870f438261c3ed616eb0ef58206c2e360aeb0acd8ee063b220b910b2087b042bc20a711ac0c79243c1125818588829c419121e0898c0c7734101121818bb88281c3c0e09070fb585bac3bd6169b044d8786c14e21d9105c88322416221e089840c2ac43c112081854d825c27e0315d10f044bc06137a0ae29b80c2014185216189d80c7644172217111180c77842c813d018bb88286c13361d9105c882244620317e10f04484062eb236009f00c307412fa0ae29b00c7a143d5209989d00c200416e208ef06af85a0410121f531200c234c156538018b518314c2ca60ae29000c77ac2bd5) (ReplayFast.packedGroup 6 0x8950b2485ad42e8a0c38914ac2dc4155a0bb50b6882f6410120a4906124c2563e061f22904ac202461920862978ac2a8c2e461f2305818240c1ada17cb04158354c11a609cb04358af84155931158f398c85415a609030ed587c8a4c2b16e91db2829746ed132158551831cc3ce60d53056985eac3b560863052185c8a402b1ee5064a4ff9617c20b110b204df96106a27e585328d98277cb0c010bb888b9447f20aa50ff082f843c761f6b0bb585a6c2c821e090588876426dcb2a51053949b962c9a083504d64ab963ed6081b05c848b9647f20b909e72c31cc3ce60d53056985f2c3b56374506b6483961606162917b2c7c8c604a1ee893b2c781410c53b6594b28200256cb0c2b0b4087b4c2da53d6585b882a8c2b1a1d8d173287d7a52cb1ee90b74828a47ccb17a90b404b996674a0aad0ee58234c2ce615ab13d24899618ba08949e32c58bc2e5e325105058782c50cb0d53046985f2c2ce615ab06b689e96574a16e89dd2cc8943b952ba5852e85c8a674b0b710551856343b1a1f9f04af8e696155a0d6d1edc8272a434b241905564fa962d022ea593b487c8a6d4b0aa30bd5825ac152608629952c5dc41a5a095505aa87a242d9924a5846987d4a714b0b710551857e4103217f69f92c2dc415461ee90b398234c3c161dcb192882ab43b1a35258ae68d2424a4b08fd0b2c4e4962b9a0aac9492c23f43cb13125840887d52424b1729054c4f8962eb62e2586758a7126c4b15ad0b5185df41afa2c489912c234c444b15ab0f914f09616e20aa30ff882bc4134627c49412c2e842d0130259630879ca404b15910483877ac3c3537c5854882fa24f8b32510b058242c2ea61ed3046582f2c3e9a09ac92e2c5dc4141236c494e2c306c172131c5850888622438b1e35040885d525d8b0811064c4db161802177104b082d842c121667064c8e00465420b5a9262c2ac4177138c58658829c2518b09ad0f56893a46c320d531d544dd1615461dfd05fe82c8a568b094d0f2689062468b3545064a8fa1415293545844582a2c1aa608d304598772c54093e45840082dc41ada17cb0fe5820ac18560d530ba98234c3da60b3306858222c3e160ab30b69821c43f623ac91302820d43faa39b9044a834842d0217e506a8878c41011318584b7833bc1ad93e858400821c43f620cc1069085a02550b083517828afe411160a8b0b458354c11a60ad304598772c2e662a049782c254c3ea60d53046982acc4c0933058ede823f413f93d058ad685fbc135e0c1f060e858d411fa1ebd04fe4f8162ee2169b1f448c8124c0b0b3304e58a816417209ac9902c30042ed6095b066d859043bd22bb09c02c23f415221591040d87dac5ff3095b066d877a43cb13bf986488782257f30801041a88da247f3081b0b0d87dac13d60a87059d8eee253f317590fac877da43f30c010ad682eec13f60c1d0bd287e942c6a1ed4917cc20042d021de5064a82254106a1764947cc56b43dba0c1d1fbccfdc42ff52f798b1a82a4411fa09fd13648256266f3095b066d8d3c27af3083b061d833ac2dd60d5b0b6d8d3c262f315db0fed87b643b712e798bb887c143c120891062c825643c320d190f7e8a1e268f31f59123cc30a43dd1387985f48226250f317710ac8822443c121f050552821642e313bb99c0082a9257731f6b040d4cee613963a191edcc354c2f952db98b6c87f626b73087115a487ec273730801066085d9263731fd50b72832527d731765044a4bae612e61ed30f4549ae62dd23ab986a9831ca557316a305438311c70020ae30bbe830b42c8a1592945cc5a8c70023d70905ccc2443d593f398f558a4642b553739855185934135a09cb0ee58354c11a617ab0ad5894e62e461f23149cc290c627309030431484e612e238d118404b8e6139a0be50f7a498e6668239409d1cc286c68620d70991cc775417763c398fb58b0e610361d909a1cc200416e217010f808218418c20a610b3087984168e17c7051382a9c2b4e17a70633824043de22019056c823d451b21ead04e58772c1aa608d30be582a2c2b56256906b68325418ba39190b914a3663d9a0aa319cc8f9644ad20c9506b685f2c3f96082b06a985d4c11a609cb0f85821ac135a17e510acc35347cc13e5985518222c19160a8b0b458354c2ea608d3056985f2c2f56178b0ee5876ac1ada09ad0b32835342f2a08630b0e85c4c1a45339985ce8b664723228e896ccc56b4154616a3064a833942cba0c5d0fce85b942c6a39190b9187aac1aa60cf30565820b41a260c930fcc87b1c11fa0a910eea8bdc4177617bb060e87dac19d60a070b438e00415c60abd04fe4e46612f208c6948cc354c11a61dcb04d687ab46c330b4d06a6890627433080104e58772c1aa608d304a982a2c56d1241985b882a8c116617ab12b04806610020b010b8087c043e4e2ee91af4895a472d20a65054a4b7a613ca0c949af4c2a8c2f96082b06a98234c1396086b1e744bba61546088b05458eba61aa608d30bd58772c79d309ad0f568d3a61a9a23c09274c26b464221eac9474cdca4154530e984008779418ba16811bb4c5c8c4ed309531db4c354c3d552b6992b4835b446d30c95054a877946ad31e650b40495a62cca0a949cb4c35b413ca0943064a8222c15160d5304698aac43b960d4d04d6489a613f61f6b0f1d82a9268d309e504a18325478c217229834c20042c9a0a651b30826b42b4a1e9504e58cea61aa6098a91d4c2dc4154617cb04158354c11a609cb0559821ac7d5309ad0f5682d341a9a25609d54c20041666088b04e587ec42e2a22d104d687ab41a4230910bf2832cc2ea61f0a9b94c222c1516168b06a98234c15a617ab0ee5876ac135a1ead0b918353457c12129840085f1452c208b305598354c11a60c730fa985a043b5216e89a14c20243b121e089c14c320c10c528298bd58ff2410d5202986168564a7f930d530469831cc10563b4906b64af262d523f3099e4c564c137209689ee4c5bac11f52dc98bb885a8c2b7a0ae304a282a943e0a0b190f0485a443cb1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4c9141c5c741a3a2f649641cd134640616e910818dc0c2f523b7d06b68f6e41a1537038400897f42d0209530b698354c3da60d0b0f55830ac2eca17231132835b24207088b0b458354c15a617cb0ed58a80e574a0d6c9901c2dc415460c730b39879cc79ca0d53046982b4c642a0acb0f05876ac3d461f231fe68578c13c60c2505568d7f61492082c92fec78a43dd21e731e7282b4c14ba2efd8ed585c8a6dfb0bad043687f7c79ca3745124687ba42dd21eab04d5876ac1aa6175305698254c1616168b11be8edf610020a0105908fae246fb352d04004f5f611be16af04b38795c2bbe083f1b604c5f62d5e09670f2b8237c2bbe083f0b1a8db0254fb26e50b26829947b8215ca963ec5c1c110e247d8fb585bac2ed6169b050d8e2b27f7b29bd040087c8c79ca1eab0ed58354c15a609530b458e9742d0125bd93728d18471b929bd840087c8c79ca16e90ed582c8415a6168b064a4aaf62bca1ee5041648af615ca09cd0f7a4b2f62c2217989a5ec5d4c16a524bd85e283314138a2291139885eac10d60d5304698222c10563ddc999ec35941529233d86398342c13963c9c9a9ec254c3ea60d5304698272c427b086b04d68ca743d59363d8bd58772c48793a3d9a7682a52547b17cb04158354c11a609cb1a1ec21ac487b09ad0f5682dc4154615cd0ee688c425fbb09530b698354c3da60c730445830ac7bbb2fad0b74832542cba0d6c9ceec2dc418921e1098eec200413961dcb06a98234c12a61673054582a546eba1ee9056085a0269bb2c5d19dc8b5b271bb0a6516d64a376185228c8986ec7dc43c2120dd8ad68767411c92f5d866d825626ebb08010b3982a2c2dd20b21064a48d762d6a17649eaec256c2eb638789aaec200411660ab306a98234c18e6088b0fa985ba44cbb2355064a4e97610020979054a82b043dd13c5d8f42894b258bb269d1d0c8c17411662f9d1c8e4c1767d3a2b9d0bd58be763cca0d53044582a52773b2bf917564ae7610023e9d0bd5821ac1aa608d306398342c11161f531e4e85a027d3b0b71055188a447d51269d841588ea4553b08d31c784ca7616e22d6105514f27610020b71055182a54192a1de5059085ba419d20bc50b8e87ab4135a0d6d041588ea411a6176504358b5824a3b1fcd04044e476100208b305598354c11a60c73044587d4c10561681054a832543bca0b2113364d076100224ed16b68d7b46fda31ed04598afb4156537ed840085eac10d62bed86a98234c11161f53100a85a026bdb36ed18f685eac75da086a98f6c8a44135a2291138887ab26ddb08b305598ebb61aa608d30445820ac152a31b91a76c2d941ad924ed84008272c3b960d5304698254c2f960a8b054a8325463721ee511b6c35b416ca168096b6c2dc41546158d0ec6832b252db08010ba087d043dd22eb9054a4d9b63ed61f9a9336c35b42e3a0ce89536c7e4c184a1e0b0469859cc2b562bad0f744e1b610020c95054a82c841aca168097d6c31cc11161ee90b8e82a52575b3c6519d6c2c743e4523ad98dc835b27b5b0b1d0f744b6b62c9a15b49ad6c254c2da60d530f698222c18562de91756c95a41ad936ad8b748bae419293aad84d485a02555b0c010bb882e443b221f1106488ff842c8138ad860085dc465220b910ec88ff943c11372d8b9b87adc4e6229489596c7aa42bd1332d840085ba43dd21da91a96c78a42d01252d8f5485662725b2a110f044a4b61546160b04d58e13418492e2d8bd5821ac1aa608d30639820ac6e9a16e90f7487b1c2b5234509c16c58a43dd1282d85518278c3c0639a49fe6c2a8c18e61e7306a982b4c2f9617ab0ed58218c3e4617230f018250c1ad929cd8551831cc14e61e7306a985d4c15a617ab0fb9876ac10c60a190f7187c8a699b1ee90b14820043dd216e90514856a41352214c9ba6c7d4c2ce6082b0f74858a45c99234d8670894227a9b08010f7485ba41452162905d4876a4429b2b6506b64f9363efa0a589726ced941ad9364d8bb582eec2c821f1104ea4c9361ada086304158234c10d5344d84e58a1943b95384d8f8985c8a509b0aa31cc682ab4671a17230b898218c7ca236b10bd54ce363d5615ab06a98234c48321e0b1d284e63616e209cb05e58354c3da608b3048589a3674a208089d46cd234622a34789946c2a8c10c608450f0283092691b3ce5123c492367d6a208d043387e5c7569208d840082dc415462bf5064087e4418a20a51184a87aac13561dab06a985d4c15a617cb0bd5825ac3be61e4b0f3985a2c3dd216e90f8185ed4176a171d0f26835b410c6165d052e8217418720c950ba282cb415252bf5840082dc415463fb50f8087bc4612a1eab04d5856ac3b560d530ba98234c15a61ef30ff98212c2f9617ab04b5877cc3c961e0b0ee5879cc2d161ee90b7487c0c5cea1e4d0431899d42cba0a5d05d4821742db23595054985d14187216b5044a4b9d6155a3a75133ac24a41ad93a75855182ea42b522875064985734184a3e9105ec82ed250eb0aa304318211475613fb5921a8eed46f6b0d530f558c252776b09530be582004612a1dab0569879cc4b6b1ee90b74824a43c523e6506b64fad652921e730569876ac61293ab58400890d465aa086d188a87ba42dd20a5d0bd4821742e461eab04d5856ac1aa6175304698254c1166084b0bd58792c3b961681046082b04746a0aad0eda87ed41a6a09031a924e8d616e2094d0f268ad14101234910fc28da92486b080105b882a8c3d4a1da50fb78c2543d5609ab0ad5876ac1aa61753046982b4c116617ab0f258782c3ce61ee90f8185ed42b6a0b0905ec87934412932d584008f554612a1eab0ed58354c15a609530be5879cc2d160d6d0f7485ba476ab171d06948cd56112a2355859085a027aab080105b882a8c3bfa17fd0ffe82eb46e8a3ce50f55826ac2b561dab0f7485ba41aa61753046982b4c12a608b305d9877cc3c961e0b0ee585a2c452a094d0404896542d02319505908d656165a0c9492cac200411820ac10bda4c656100216810b1082c841242) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x313b860085dc42d461df905fc85f3c19f20aa50f1d82cec3ed609eb0bb58586c70771d9105c887c4417c216409fedc2acc414227309bedc206c3ed609fb102d4af6e16e20aa31ba68b8b411a6086305598782c2f0a268c98edc56b42d461fdd041e87d8c11c609fd067c898e265b70c010ad6830747ab609fb0b2087dac3e222c38986dc56b42d46080306018307c113e0cf9163e85a341945235b8441856d27ab715ad0af5877ac17f63f9a9cadc20043ce6168b0b7487ba42cba0ac1044a4996e2b5a16a306018280c149e0acf0548831145ef217790edc876f47af1205b8ad68fe6e15ba0c1c97cdc7b5c126e1f3704db8ae6e2b5a0cdd056e830745b3709fb0efd82fec3ed616eb0ef58206c133615eb15564da6e10020aa3110d87b243d6e1e01068085eb418da324905db831cc14e616730f39825cc491a0d530ba98234c15a61ed30b8585eac16161dcb0ed587a2c2eca1f230b91822542fca16430b7a8218c13c60aac910dc20046dfa2143050f85abc12ce1e57046f8577c107e0ad91d598db2c58d60a0116f5880ac4d7226ea96f5c5aa413521da90b2785b3c11fa0a9106228bbae12b236eb9e1c8336a4dd70b710ae9822cc2f9617ab06b685ea43bca16e90539859cc12e61753046987b4c2fa615b30ef982c2c3c161dcb0f4582ab445f233c304048a9ac62d70aa3060285b44184a0a39064982a0c69212a6b8614830142da21ee104444b1ae1002202b0b40878a43dd20c730539859cc1aa617530469820cc19e6084b056585f2c3c56172b0bd5877cc3c960cab0f058772c1ada0aad05ce8e7747056312b05bc85b3c7e563f25120c8d4ac7d220cd106b2876d27e570aa30f5182814184a09850f42820b43cfa09e50661879726a5724190f4183344180a0a389895c56b415463d7d1360898e451f2089d04fe8a2e410fa08fd0b718593c49a208629c15c5aa42b520ba912e5480ae12a616d306a987b4c18e60c2b0b74835b42d5215a905d482e744b97164f0b6782de4188a3d7d17bc85af451f136cb85968a02c57163b4b1f22878a41002168104a98354c16660c7306858222c10e216e90b2e88d7411293b4b8400878a42d02095305a987d4c2da60d530ba98234c3da60c7306858222c186609330bd982d2c1566086b061585ba41ada165d0ad482ea414ba0895048885d9473c608b50f7a822c25717080105008ca2c1aa609530be5835b42f5216e90539825cc2ea61ed3058587a2c45f21e4d11854ca2e10020c7306858222c2dd217a904908588476fa0d6d0fe5820ac2ea608d30bd982acc10d639e29185c2dc4154609530459833cc17e617cb0bd5835b410c617a9068985ba414e609730ba987b4c16161e8b117c8253459e608089405c200416e20aa31eb9828043dd20c730539825cc1aa617530f698254c11660cf305f985f2c2f560b0b0f45835b445f217a904a6879341012086306898b3ce3f0a2b731fb982de42d9e1f43049885ae27ee715ad1ebe898e45866089d04fe4adce10fa08fd165e8593a7ae7080105b882a8c3dd20c730539859cc12e60d530ba98234c3da60953045985f2c2f5609d30ef98232c19561e0b0f4585a041ada23b304f185f8c2e9a0c250404826144b6123b3840082dc443660d65066087d343d061f09051c486ce112a2fd3062e87e74746a1f4c9d59c200416e20aa30ed6824a43dd20c730539859cc12e60d530ba98234c3da60953045985eac13a608cb0b15834ac3c161e8b13898874c2d023bd305b28218c5fa61f4d040487e14184a168304028f0ce197a1f1c9619c5a8c4d823d7d0571826f44c7209fd06be8a3e25fa70b71058485c242d813bd38494820043dd20c7305398354c2ea609530b1585a0416ca28a290e9c200416e2355316a98354c12a608b30b8585a041a520b650f748225414e616730bf285d4c11a61df30ee582ab43b9a080904828320c19a20a3896a9c31cc76913553840082a8c50a60d5306398272c3dd20aad0b8e834a4112a168105a987d4c2ea608d30f85821ac478217e49429c2004154609530bd585a0410c60d2905b287ba47126089491c9c2a8c12ca089518c987ba418e6389319304c64e10020b1d069485a0412a60b5306a985d4c2c9609cb0f85856d4155a0cf50bf24e24e18e6167306a98234c2e161dcb1c9285f924e27080105008830c2dd20c730539859cc3ce60d530ba98234c15a609530ae9820cc3c6608b305d9833cc3de60bf304258352c15960aab0bd5858cc3be608cb0b15859ac3c161dcb0b99824a46dc60965044a8b78e1a421e2111b18e78e16e20aa30596825343c9a297104044db8e126a34e29371c2d6c2eb62ae38fb5833ac2ed6169b060d8e2b269c722631adc82de42d9e236313b18320c140a174d13f049d8e154608630fa68361457852363855182ab472c608631de18906272c70b71055187a8c19060a05061287f8c14921e1d04168c98e2bca08949131c200416e20aa31f91822541a4215e50f108f5f475460aad16d18218c105a0a4906128578c17c61f1c96d1c2a8c2e2608930649830942f3216b90ffc8593c2d9e0c451df24ea8e16e20aa314518218c3e9a1f090584830941b0a2db89451c2a8c13c61de30f8e4fc8e16e20aa3050a834743c3a2dc3141182cb43dea3e230bf185d34184a0809042485e242e413e2385b882a8c10c61f4d0fb887c2416120c250438836142f0a1f31068885c8250470b71055182ab46786080910c88218c77870c9315e1c3014184933c385b8831243f12172096e1c2dc4154636c3059685c4c10c60ac31f61c7f8c3b9a20c89b61c2a8c155a2cc30f5182b0c2d860d3104fa4b30e16e20aa3043187d343e261f0906124830e2d5209a90ed48593c2d9e08fd05488311412b20cdb056d87dac19d6081b047587a6c715921438400892345906364391418810c3dd216e9058e834a43e461eab0ed58354c15a609530b458cd5240870b710551831cc14e616730f398354c2ea608d3056985eac11961e0b0ee5876ac3e4617230f018218c2e261f130556830943e12) (ReplayFast.packedGroup 6 0x2baf04b28ed2418e60a730b39825cc1aa61753046987b4c12a608b305d985c2c159617ab04e985f4c3c96162b0695859ac3c161dcb0f45822541252226f0bf28f1bc6f5e239304a68202450ae326f84028309244df2de304004f1be100216810bf28debc47260cbd04a687c7413c21eb50b604debe3c9a0aad067a88d6a575f16a306b685f2c3f96082b0615833e41aa61753046987b4c4d820c7305058272c2f66080b0559821ac2da616e90f7485aa4615e284f14974c2be1002170f040885764665a1e29066785a043f8609a9042782a44188a159115dc8c5e2525f17e917474c4be1002171f163e8c0bc1ada17cb06158354c3da60c7306858222c2da616e90f748edf46a59302f8b518ef3c2fbe0cf913608a13c579d3bcf9b2182002579f080105b8856b4154616a30b46835741946160304c182b8c7692282904948344c18e60a730b39825cc10c60d530ba98234c3da60a0504a9822cc15961df30b358782c3b961e8b0612896c414720985040482c2419a20aad1cb185a02429f3f8f04528d13c2b5a16a316cd89b04183a0a1d16418a13c2fbd344f8b5189b04409e284f85298214c15c5204f904685f7a7f1f3b8f0ad68b66c113a0c1c9dc7cf63c2fbe208d150b8b20a7b1f15ad04918b1f419f226c116cd83074143a390f115b4ba3e15460d6d0be587f2c1aa617530639821cc2dd234cd1ea685aa4109e1fa9066782a44188a328b05568cde43ed61e3b055287fe4184a2857064982112721f08010aec8fedc2e1e0811137b835b4505217cb0fe5820ac18560d530ba98234c3da60c7305058272c12560a6b0bd982acc2da616e90f74822f410521e290b40826a4109e0a910ac88306c19d6175b132b87fe4153126f7957285dc42d362b3b060d833ac2eb61ebb1ebb85ba43dd216a90ad482ea41052084f066782a64188a3f090f828c2027aef15ad0639829cc2ce60d530ba98234c11660bb30bd5834ac2cd61e0b0ee5822f44cae1ff9060282814153224190ece82ab4149a1f549fdbc2dc4100a374d06148234c3dd20ab30fd98782c3b96086b0639829cc4e62285706a985d4c101217cb0ef9825341ada316b055648ade2e3e168d05c18328c188635370b878dd3469ae26d704698354c3d9608ab04358212c1a961e2b049a8b0da6a6f0811109b82f4417222bb91b6b484de18023c370fb585dac2d362b3b151bc59041436343119f04f0de103620ba961bc5a8c100a374d06148d1e411a60a7313988782c2ea60cab18eb85b8c15c60bc30ee18333c2b3e0ba904f28fcac3de931d785518218c3d060d8512d84db5e74722b3a936bc31cc1a16088b0b7487ba42cba0a291f5c4d35e1ada17cb0fe58354c2ea60c7306858222c10e616e91a668f53476fa1fa891abc56b4183a3f790b6e4d55e10220d05064c8df142b2131578b4d8855e3ed63e57840d8b95e1722365785f0882ea4caf0b7105518309450ae080904a682ab419260863054187f8a50af0b710bc482124149239e305564de5e10020b7116f385c0410c217f10f2385f1c154e15a704338319c124e0ad915cd8ea5a5d2f087d047e82e643d8d3a978f3389234792e229784528db02792f3f170ede85af4158e28f905ce8d234412f20431c164fc5e742e1ec7047e82a4413fa0a07048387dac3bd61e1b0ac882f8410221fe11f024c45e13fa211785038241c3ed61deb0f0d8acea742f3217150bc810c7691321785518d134640616e90f74856a41ada28290be587f2c1aa617530f5587c8c2fb20d0314968218a47cf0d87157182e1a5bcf0b7105518839c131a158d0ec685a9c152e1e3705178217c1abe0aad056c8772c11a616730ad587ba457361f5f19d68f59241cf369b0f2982b64414d37678ad685a8c2d7a09bd16244cd9e16e20c2904028d2c44b4e1f711cb3c2dc41546374d1a668af6c11a60c730539896c411e60d530ba987b8c2c321ef30ef9834245b7128678bb885a6c2bb61fdb0f0487b64498927a785b885f2c10560d5304698272c1566251d05564969e16e2374d1a668234c7fb521a78f16895427d4f09bd06c182b34122526a78bb885a8c1a5a09890f0985b32794f090904044b29e3c5a17489a53c5a8c3f360a870ba4878b415c520a7860085dc4424e22270b28879443b2e0a57066e833e42b5a0add060e827ec3ed6171b05384849e1802177104b083584174e16670ac88c89e19ba37da9113cbe6c63b6313b1413877bc183e2b9a9413c30042ee215ad0b51834b4467615fd04018300c14060b630fb685bb414c61e63186d8b1f419f21f350651898e4151a3c070f4082f841722081b060d8286c2c361f6b067585bac13d60b1b0b4d8796c12b60cdb0fed822ec17761efb05f582e6c18b6175b05ed87aec2df6089b059d830547b0e0a9106488293c17d21e690f04824b413a20a7105d8876e42d0a0a250ac48ce1c1932088f1a66820144e6133878b7e829542da93d878bb8834b4760e16cd0f048e21c154a1ff91543823f43cb23805058c827f2550f0a4f0f34876e4159e2c878f4287aa44e6216e89c43c30042ee2094905a4829c43baa1dc10b7e8a122760f177106968302413a2092d0538877543daa0bb1047e85bf417d21e690edc8289412721589064c87ca410aa17c09e03c30044176081b060d8286c2c361f6b067585bac13d6176b0b4d87e6c12b60cdb0fed858ec17761efb068d8316c2eb60bdb0b9d87aec2df6089b059d8590411ca1f1114dd8bdec11fa09fd0ede8223c3bd23805129285a1457912f7b8bb88293c17d23c7b06048b9ec2d0a0a2505a287ac414e217b90ae885aa471623f3104474b9ee2ee20aa5173882a243eaa0a710b7e8d70278f71771069685b343c121f550ec4832c43b7a0a710447822a41862374d15ed878e411a61e4d05128772c155a1ecd0ba44a6ee16e217710bb0820443fc2088f0f048dd343b120cb10469829c415661db304a8820242c0a30bb84a68222241770c010bb88ca443b221f11064888c825677176b0b4d8e2b246770cdd056e856b4183a32db04fd82f8455c9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f9054e8255415aa1d90b948c5dc42b5a169b0fcd82c1c50ce1e0906ae82ac4192217492208828b42c455891864787f7c176e1f5f0f3385bbc155e09df0b2b9bc466e9a240114b05dc4652c208b3055985acc1aa608d30569831cc11161f53041587ba42dd2592106b68e56c7cc97511853c94782aa2308270ff38575c3b9e0b2f0b578794c15b2313aa888c7a9c2d2e0b3705378297c3cbe175f046f877bc15b2233aa308c216c55c60c5aad08c776c55c60bdaa508c56b43bda0ba70ecb82b7c2bbe1e53056c8c76a98230d6d063e85662a8230b7124f082a8a88230ab116535e046149a0aacac08d2f842e0a0aa505228855c2ee2169b159d8782418361fe10ae882b34752167e18f1d82cec3ed609eb0b0d8acea97c317710b5182b8c2c8a3e570fb585a6c5676161b04f582cec154a0b050f0483244156234a6a4f0c57343b9a3810a8f0c200499c216a50f52826942c4e0a1705eb8573c10de1e6f05b7823bc3d5e0ad9317094b86452e5360b170c22543d161ed304b98a8243dd14ce185519e18413ba15dd0bee8769c2b2e08b70497825bc18be0cdf0b6f82fbc15b2229729b09dd86d6c20d0eabb0c5dc4144a0b050ac9878b43c116b6190b88a3746dca1ee8a9b0c56b43b7a081115cd9c584d542159106be823f410360c1b147c87dac19d6169d1eae5c5862b5a0a9106489498413fa0d7d056a8a3e4153a169d05aa85aec3b761f6b0ef58256c11b63878a930c5dc4140e16070fb5833ac2d36095b0bad8782417d21f05064c5e18616e20aa335d082be42df21ef90fe385f9c2dae09d704e7830bc3c5e0d2f0f9782b6454da2b9b05575ae8610020b712950822042f221df104a382d9c17ce0c17064b8265c172e1f97042b8785c15b2229715cd8595c3f26248d1d0b87b9c152208fd355082b9c185220970f7496a86689a3202b550c76f41022202504fe54a86bc421f93066282714e142098d0b5382a5c1a6e0a2f06378217c2cbe0d5f2450de4843ebd70a19b969ec842bfa0a67062b856dc115e0cef05af87b7c3bbe79210fef5ec8645222731103887ba42dd2612104308791c168e17c7051382a9c2b4e17a706338799cf2430ad915cd5648676aa0800b490c30042f021f8110938259ac24308011414878a47cc95e21860085dc42b5a5901052082b243b920bc90be487f24168e1f470fb38575c1a6e0b37065b85adc2b6e1db704c082e0419da09ed0feb82b64a6021e533ae085d5c3b7a0811044c82d6c2eb608db0fb5833ac3bd6169b05438306c2c0e1dbb145c8564413fa0c91056a87824159a1754bae0c2dc42fd2374d046982acc3b661fb305b9823cc3c160ccb0f658772c10d61e6b3b4087cd4f982080506128a15c1012094d055693e043ed60a3b0f1d9fc02f9830b710bb882a8c11f258410fb58206c2e361ddb2b2082ab43d9a43810404824242c0a0c250b428324c10c616e332a087824192215910bb08222412a20d390b01886442c7a2f79046b8228c590e1e71055882b5aca8316a30f4d8566c19d61deb056d8291c130e0ae30bbe8f9342b2608d705e18b21c15ad564185b885dc4154616a304a687934101208630ec48a15c1a260c250ffc878e42c720d8305718261c3bd6159b1f805610616e2169b054393e04155a094d26c0820243ff22857061253e0616e20aa30f6690e04101209090b028309419260863041685b8cf101438185518a15c3f9a276506125360616e21771055185a8c129a1e4d161f8202410c608e50ec48344c3e761e09057185bac2f0e3ea6bb40c30dcd5020aad0402830a46dfe0c24b540c2dc415461ecd2c4087dac100a0c2506498292410c60809041685b8c12127881847a98c02b1031ddb051d878ecfe0208f90bc185f441a717f0185b882a8c100a0c25067c85a1419260a4905528218c101216e3048482a12a60321430bdb58c062ee216a30b4d822ec17760a870f048305415c60c910bbe87752b2030c0105b8856b415463e1f05d285e943f4a086505138789c2c2e1dd70ee7831bc14de0d6f0bb7833bc15de0d81047687bb4135e0ad914cf8794c457e3e7f06078dd34100a0c291bdf8234c15660b7304798782c19961dcb0435833e4184a1685107f8dbfc155a0c9305248e5fc10c608090fb585b8c12120a3b05424dbfe15463cff0fa68969c3bc615e9146e4f3fe16e20aa30ba685c2410c61fe90bc2857a241ff25df055287dac12760ceb0f5d8e5fc155a0a4d06aa825542ec2163d1b804e5fe16e21ecd05248f29c7b3d3e7f8ede8204416aa16bb0f5d826ec3b761f6b067585bac3bd60a870b038296c11b628b9065482214153137bf85b885fa46e9a0805046982acc3b661fb30f058772c10d60c250b428a15c1012094d0b68822242ec23805195fccd9c131d22bf847c8ec7c181e374d046982acc3b661fb305b9823cc3c161ecb0ee5821ac3cd6259f0f9a85a8c5ebe25df0fb585a6c17760a87161f82ab43d9a21f90b6a82a442efa098f057185b8c6fdd2c3f85b885dc4154616a30526825343c9a08090431876241a261e09057187f84137a3ea70faa88e243f0d25df85b885dc4154616a30f1d85aec154a16850612878142c0a086304048344c3b121fcd0556829341aaa09550ff0826f44a912f5f840082dc415460d2d0ffc82c142e0a0c25142b82024129a0aad0f668324c10c6082d1ef78f67c3ed616bb057d8ca942d9a163d06aa886442ec20a190444857a4136a34cd0639825cc1aa61ed304a987a2c64c616809ecfc5dc42d363bf910fc4967e3b5e17d118cf4a67e42861eee98cfc794c2f06168d05ba825ec1af60b7b0bbd87dac19d609eb0ef58576c3e361f070b2d85f6c3ce20ca30454834e43d7209d89d8fc76f410220b550b5d87aec3b761f6b0675877ac12b60c1b046d8d55a7c3f37970eef82f7c2f4e1fa70bcb82adc165e165f0f2f82b7c3fde2bef046c83364109e33670b874bfbe5ea20ca29bf7c2a8c10c61fcd15ed4afbe429e0b9d1f778c4ba7bdf0b710556877342b9a08091f2882b443ec208889f77c2dc4409e) (ReplayFast.packedGroup 6 0x17bd048c82ef415c60c1d0534823742c8209d50eea831543c5a3e210be0519a62b5a16a3049285c94d35217df2dd4825642d524da906679c1a415d20829054c85ef4177a0ae3060e87a4c11ba1dd4b834c2a8c18e61e7306a982b4c2f561dab0f9185c8c3c860d4304318780c79c95ba98ad685a8c2d260cfd0571830742f7a0813054c876743ea94da98600856b410d20c690b2083074177a2124b4d4ca13c2d4549a98ad692aa43eda16ed060f8223c149e08110548823f42b226aa1050d8794cb55316eb0ffd87b72955374a90484984a4d95271290f0b857bce8516ca98f0782b9ce85174a9b094902a4181e0a0f0efb82a4411fa50a90b129ed22a153380528a48bfe2815315ad3894826bc2b1e0a91047e9f4a45b361d91040d8786c3ed61deb066d8241c7a0a175d04ac5f4a62ee216a30f22825143c12169b0acd87dac3bd60a0704c3924a6651209fcb894c3004c45215acb094c2294f69141298b5082752fc53081b0b0d8786c47f21f6b04f5877ac110a169b066d82a1c1676090716e48a2e2c4535f4929b082e943f4a3b1eb614c78243fc21590ba14c2dc42ee27b490452858943ef20b79067c9af24be920c0f0efb87c3c2fee080f05ab8e01417ee0c8f18ab923243fc23428b5e4c200416e2081f0f5785f5c179e158f050f82d3c919208093a6487aac13561dab06a985d4c15a6095305f985f2c2c561e73396482ba42d521da905d48bde42d020d6d0b1e85c0c16ca1f1cb964c20041ad21e29049485a041ada093106a185ae2e9930aa30f9185c8c2e060d030f218350c649948c9845982acc1aa608d30f55820acb4615f498600856b4a6c20ba50fd28360411da3e7ebda4c56b42d46414906078283c3bee2d9b131c89b04152208fd1c00827f4113a09bd060e82b8c2eba094519bc8e014a2931f6b040d8d95a829315ad0b519f124135e158f16cd898e44d820a91047e8e00413fa3d050ade85d7415c6094517755f126180215ad2ed882e943f4a0d8104769a542889309dd0ed38565c116e092f04b78317c19be16df05f78343c2f1e4f89840894d8415226789849285c94114a23f90ac85ae26ea2208c9041287b143b8a790939f8916243b4e159704978317ca3120cdea2c4df224c31208610be382a9c2f4e5189856c97822c3136a892b4490a243e4a0ad905ef87e9cd1e1568984c68325c126e0c2f30d894442d5130af905f387b5c145e61b12a8850a26f1125e08be44c20042f221e470bb385f9c142e0a97062b9dc42f1130c010bb88218412c20d6105b08251c2e8e1fc70b1385a9c3f4e0a670b338349c52c2159105598206c18361e1b046987dac19d61deb1ba682a1c2eb609070b638ab443b7a28b8bc84c200415920b4705b38275c17ae0d37045b856dcee215e098ad69cfc4b7e217ed0afe8319c10ae09b70f97823bc1abe16df05ef8307c52c226e3045982acc1aa608d306398222c3ea6082b1ba68223c3dd216e90408876f4105259210b5499ac415320d6d041f85c94175215a9132d56fc69be245b1067c9a3c2e7e309dd0ad38265c3e6e1e2f042f986c494214df1b6b8967c417de68f1045294d84dba159f1840082dc4e5e20c610b3082fc42fe2086704939a3c4573608a505bc8799ca6c215c70563830a4c9621ee8b978da3c4114a0b79067c9d3c4a6c258913fe896cc2e9e31e170f5785f5c2bde0bcf38e882d3ad1e3557123b882b6419b21ddf0bd382e5c156e0d2f05b78597c19be6f110b8751dc610024d7136b88ae6c3bbe17a705cb82adc1a5e0b6f0b2f9dc42dae3675104d7535c612de2b9b066f555c68b620ad926d89b9c482e243b126989d9c412de5db105f7505c6dba276713fe8934c2dce30a2724388249aece30aa33fd8831cc14e61e7306a985d4c15a608b30fb9834ac3b567bb10f919ff44b0e267b114b08268c714a161d0b9e561c618de15ef2438c98e44d8223e718ab8e004d1617fb18f7485ba4cd627bb13fe889824cf632961061485fdaf76343b129d88a584139e5db105e754ec618de5db10af750ec6182e1e172ed8c9b0470025360a6d8c287c3dde3d7d29b0962428b6317a705cb82adc1a5e165f066f85f7cc363296104598354c18e61ee9335885ba2ed631ecf0fd78a582cd630801045982acc1aa608d3044587aac105637450f9185c8c163a0a5d06b687a94134a0894b258c79cc539a0ad30f218bbf2d163080105b89bb44aba253612c489b744ffa25b31063085984158e0c290f748db943fd15b318400934c4b2621ea504d287b3c3f5e089514b08cc2411154d31840087b242dae1e3719248fd2452c15931b09882eb410da3a091e7287ba2c26352313de8898242e9e1ee90639879cc1aa60ad30be59e8c63b565a318f9185c8c2e06723186a1835b2a463080105b882a8c13f215f90bfb8793c1852374d1ea68234c14e61fd3047985d4c3fd21df30b7082d043fb17fd1840082dc43f220c510573830a43dd235310fec5ef4652c208b305598354c11a60c731ba687ba417ee1e2910945b746154615dd0bee9dd82aba317a705cb82adc1a5e0b6f0b2f8333ce3a329611094822cc3c520d53063987ba2dda317710b5192544144a0a450b22831143c120ae305669fd443bbe17a705cb82adc1a5e0b6f0b2f8337c109e2961045982acc1aa608d30639820ac2dd23b490ad4835b2fea315ad04de827f41226095d064e8a3e2cea30c010ad685a94174a1fa505138305c3bae09cf0637825bc2ede0cef06c0823b452c20ab304698dd34181e69519d8f8f9fa92a32d9b131c89b04cfc246112c0882a9488a21ddf0bd382e5c156e0d2f05b78597c19be17df14b0822cc15660d530469831cc3d56082b0b748ed2454056451852e835b288a30c01069694d84d3224d910fb585dac188e2b3b39488db5c18360a1b0ff08321419d616eb145c82fac180e089b067d85af450a20a710f4687ac47b621640a6c8c206c147616bb1948856b49d2216a2acc8c2ac42e9169918bb8856b42d460a89394887dac10360a3b0b5d93a46150a1e1304de827f412ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4344ae62c78d457356cc58551826b43d5a1e4d1f30593162b5a0add066e830742c6a2d9aa462c8a44154609ad10ac87ab2818b0d4d059e82dc43f2a16ad06708ee42ae8b1f0d041a995144d3a1fc515428e8641ada1665146258d1676020c00a1a2c96d410017d459f9c87c8aba8b09992aa2876629a8b0c01119085dc2aa8b1785053e59516106a34dca2a2c7814167a1fe2aca2c7f5cf70a764514b082acc15b208d30fa999a14dc8b08010ad08a092ec8b080129808568417426a452ac285a02d48b0ad925c29aa1410020aa30ad082e842d0209530fa985b4c1aa608d30f6987aac10d60c2b0f6e85c8c1ada17fb06218250c14860d430fb5858dc10c60ad70b718aae2f70b0d590fac85d64ed314b85846b9ce16152236eb129258e163ed616eb0b4d8286cbcf16d85855185f2c2f565558aac2c2a8c12a61f5306a98234c14161f4b04e587aac10d61f230b918780c16060863166185c4c15596685b042876f410223e25044c5aa161002208d22428d13464061ee90b74856a413520d6d061587b4c2da6352ca242c200440861ee90b7482c741a5209a91f52582162eae1f591ba68234c156629613f029a81416e20aa31ba68d13464063d4d1d468234c4c2a0c0b0f058332c10d60d6d21ac85f2c3f960c2506a985d4c3d56292d0f918218c651a0a4914165f8166e9a08d305598a584d40a5a04ab02c241cd8f21deb064889502b40b5aa11a665a81641ca2096a502c7d642eb274a8a902c56b4c4f22e571c008286c2eda0aed2d545d01618021f112094590163ba21588a202c30042ee20c910eea8352414e21ea11270580162b5a16a3313c8e00417da1fdd041e828f42bbe2e5722ac8206c18361f6b067585a6c19b60bbb0bad87aec9c321f8f32fc9ebe413a965f9860085dc419221f110f048590412121fe1064c82d54161e1f6505ac82c7c100a16790f819d9643e457af98b5192be4c4f20ae2a57cc56b42d460bed0fee820f45cae4559040d8306c14361f6b067585bac2d360bbb0f5d85bec11360cfb0bb8834b49af26b790f0487f842eaa08cd0b44829c41ae217f50f465ade62ee20d2d064885754145a0d490538825c42cea1e8ca6bcc30042ee2095505aa8ca943fc20be10f0485904718a0a7519f0585e6d8b2097726dc5f9e6c4f23800af3cc764465223bf8a73cc23f4152209d505dd85eec3ed60ceb040d87a6cf971727984de821f413f9627985439a1e43ed6081b19485b1e62ee20a07048387dac3bd6169b0f0d961e665221e08b43cc5dc4150e09870fb5877ac1036159b1dfc87642df731771292c82a9447f20c910f1d8ca4472595bb98bbe880a2d77308fd0548827542f760c7b0675877ac1ab609db370c536e6198e0cf7053b827dc11ce0ce70f7b8231c3eee1e770fdb835dc12ae5359215c85894100a66b90fc98e742cd7339d1235cc2de418ee2e57355cc206c3ed67159043b82d64c2b142b98bd8992e2f9731771054887914d8514cb98f02858143e9a21a4b25cc5a8c573667e12d089184447ce263916cd89b042bee31571c0087e4ccfb20805231c82b8c51720d130b1e85af451f20b9d2e9c9d32418ee1645261c574e610020aa30f55826ac1aa617530be585eac2c661df30b15859ac1ada0863059485c0c74921f1d051c85d343c9a0cc10f68518e62b5a09bd04fe823f41afa0877147c82d64193a6c3930ac831dad8737439261cd114477c974398bb882894148a0913056687822b0730aa3045982acc3d660d53046987b4c3d56082b063585c8c3e4657d986819d562cfb317710b519604418ee68d9055285a14cdb20ae30b71826f4fea209fd052682b3411fa0d7d0f04821dc51f21d8905ac82874509a1ec514b09e5641566172304698350c10560d6cb36cc5dc41a260d4504a28782410ee09090ae882d64a9b21f230b01824e413b221570aed5536615461eab3b2c8354c3c0a24f0b46cc5dc42b5a16a30b8282c1415c628b90f0485df42d7a1e2d06488a3e41aba0b5d2bb0877542c8e09eb043d54d66573663598b3c857da86b30aa30f028581410c61f4d13d35d5662e06555984318290c1ad9455990ab85daaf2b315ab3b2c8234c11923d90b8acc23f415222ff8b0acc7a14e99248c90ad58a58411a63d90bb2cc2dc43d5615ab06a98234c11661e0b14b08c282e4b33b693a64549663b220aa51c248586af8b32e710f045716612861722b62cc331c19ce09f704bb94b841aed4459971287aeaf0b36b8906ac87f143e8a15c50fac85d64889276993dcc99e6497321ff704879d262cf330b2f0f2f9d262f7331f8f0b4782e3c9e314b998bb885a8c11fa59993a4c87e34109a0c4d0ef7876f4152221c50aea8e6442d7559998bb885a8c3bf20bf90bfc85f3c10220a910ede8796499320c98bb4cc30042b5a1dc905e485f242d6e1fd70bab8235c10220a910ede823f411321659264ccec2416b574998ad685a8c9e32083d051e82b7c2fde1f8f05878204415226aa10ac882494f232081aa78cd8c6492321797052b8245cf63316e704f382044152208fd33c49aa82c6330c010bb8835843f4e0d2704e385b1c11fa1dbd348c9aa82f2331f6b066d87962d233172512e252466ec320a270bd38319c124e0ac727c487b1adc331de9270cc2a4452497619860085dc42d4649a90eef82f7c156e0d2f05b785dbc2cbe1fef0b878213c10220a910ac88206c1836161b0fb5833ac13d6176b0b4d87e6c3cb60cdb05dd827ec150e0c4705f582e6c2eb6173b0f5d82e1c1676466934f4828943c8a09450f0482b8c159a17bd048987d542b120a990f3a967a6178220dcb4f4c30042ee215ad0b519f3a415fa0cfd057183074110a17bd054c85ca42b3a1d9d0b208244c16aa0acd066a8782419621748be74c25643cb216a93074533a6180217710b5187c14110a1e0905718d29c3c5a21a706508cf22c1d3656931b485dc42b5a16a30f82822143c120ae31a53878b488220cb10ac9877543eba0968b1b4c2a949b520a99067c8333c105217df383482ba2cad30c010bb8856b42d46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e510538546d6fd6a6e45218a930d2fd6b080132a291ad42c6a7635261a9e4d4a2c946b58fea8d072f56b0ad93e3256ad614f2326eb55ac2f54106a5110b95ace0ec180152b584618218ac56b59e9060050ad6854a0800be5ac2994a6695cb5bc9a82a52d96b08970f1b87ebc12be2d6d0fbb8272c3b960d5304698254c2f960a8b271a502d62c3a1f3cbf9ac28643fd2091d0b9e53cd62c9a0a6505ca82e2c2f160d530ba985eac2b962291137254cd615ca0b14b19ac8a4480c943358400826cc13964865065685e4c138a5c35211a95042f26b088b1ab88a382d26b0aa30bb9857cc125628c9041c87b8c2e795e35842591b9418954e35b72299692ec6b78590b3b9c852cc6b081f06a98592c71b95a358b268299454fa1db51148889842c954235b992828842d015c3591488bf842f554c358fa98aa7487495435856c85bdac86b6545221ac28d43fdd78358552960543c756835860085dc412c20d61306a85642806b17710b4d87e6c3c120a452cc85df563d9a57d584a682ab2cfab1fd53a8851f5616e20aa332a29e754184a16050f028202410c61fcd34ea87ab2dbab16b70f2985edaebab4025056c889a2cbab0ae30ee18328af3ab654524ea9a75617aa64d4a4eac2dc41546243d18f687ab4192635fcaf6ac56b42fa2178306b88bd443e360c9b0651833ac13d60d5d05ed8201cd42a16dca16ac776c17b61f6b067585dac2d361f1b1b78593563faa7860a26ac30042b5a0ba504328360411da259ea86ac2b6415bd60d5856c87e9a81ab0ad905ef5fd5614f2080506148dd343dd208d30639829cc12e6273105b9823cc19961ecb0ee5821ac1aa617530f6985a14198a09530be5877cc16160cab0f459e1543f4e17970b5b82cbc2ede1e5f0bef833e49e2a419505ea87f54106a3e1f0ff7828343c1a159f3e2a82364b8a97c5599b38213ab8ab3157172b9315610360a1b0fb585bac2ed67524bc2ad3c542c7a749520ca82f543faa0835250894784a2225511056c828341a1a43950f778259c3cae0a1f31ca82a4411fa50a8b1caccd9c2c9d43958600856b419f21e5334909e6542f4a1fa535dc8cafaf32b61952ccac30042ee216510f288295cafc96195986d8ae6a832b0b710551972543c1a0d0d244a8dbfc2d5a0c930524820b410c61ee3049e828e41ada39b90b7287c52b92b654532d28dbfc135974958600856b4179217b70f2982b645ef24094a44ad9c54167a0d3d0f41896c2812b08d71a5882e1487896f158b1a928429e2b28dd0af485a6466cd671585518d2c41b0a15e934528218a962b080514485cc5615b22d9aa98ac5dc416f22138a18ac2f5455597d158ad687dec13f62e2106065d456180a30baaa8ac7a642c9d65158b518336c150e61c4ac8ac78f43fc569158b81830e2922b0b4d18c05c4561a9a1ee30eca584561546164304a19785610c61e0306b6538562d460ae31b12883c2cc2b57d9055151856154609ad1df087ab2d42b169d059c528563d5208e8b90ade16415ee6178b10ac300418b6175b064c87c6413820ca8ba0ac5f442f060ca3049c8208c13b158158fb5827ec804948158b5182a1c61e22866b00ac3314138a22911398881c43dd261210b7455f963ce267e594e8900928fcb171b044d87dac2dd6176b0b4d8286cf8c963e58b51823f4128a4928aef2c786cf8c96de58bb882a943e0a1e090b48933a412b179e58b548bd72b3cb0d530f7985b6293cb1dbd10e25c7963c6a17d6a8f2c222c151641e586a98234c3b9644e4b772cc6e4192a1ee522b255b962f96082b2372c354c11a609cb0559821ac63d972e5934e9c294743209ad0f568d8641aa6088b1dce5d3962e060d6caa72cdce45e2964e58f81856d289cb1fd531325e3963faa7858ac72c2a8c3e461723048189c22a1cb09032a08583962b3672a4a072c2a8c12a61f530b698354c11a61ed30f55821ac18561f230b9192d96160609032aac54d9616060d6cb1b2c20b4155943658b28879443ce15d658f7b87f7c12f23744bab2dc1a4f78955658ef985d4c1355456584008e8f42d01596586ac9c59415b20cdeb8b2c2b649cc95165b2d28ccf42f9616811c8e8354c46794e65855b834bc16de165f046c83364109e170f0b7b892f414f23366b132c22cc2f5631ecbe32c58d455595c65840097e9480ca0a95064a8234c13ca15e50fa9820ac46d9486584d687ab43c9a094d2a085019615661dcb1a1e57e9611160a8b06a98234c1166363cb3d2c26b43d5a0bcd295256e962f96082b06a98234c1396086b366250e963ea624011a9e57696100231b90f7288532eb4b1f590bac9ec62cb4b0801054a832541aca09650b40877941ad951a584a982d4c2da635ad06a985d4c3da6088b04e585b2c18560a950f5685994475a082cb952c78d4715952a58be68d642c54b1dbd189250a963b4209a10b405729618e6167306a98234c116617ab0ee58fa72f14b170306819b612d14b0b3d0f0282062e14b09530fa98354c11a609cb0559821ac7d394f25844b878dc3f3e095f16b68cee42bdd5b258b518289494494b25841885622e64b08e1147854c9612862e38b192c78ec1a761f6b0b7585dac2d367525844d8dbc2aa4b1ee9111285c8c2dd20b1d32285a4962d1a7fc4a492d4f142da57125855185a8c18e6167306a98234c2f5624190ee58218c2d5a0d1305268e5c415c56a25858985ae2944b1f190b228ca22a44b1e35389458896151a36f0a112cae24110d7c25a012827ec3bf60bfb0fb585bac3bd6171b04cd857ac6de168259398881c4665970258411940962b620bb8b012c770cb77140259688856b2ff8b33d10ad657f162d461645041182b8c13060ca2b3e2c76241a260b44bde2cccb42dd23b490b6982ea4a78b1ed30615835b2878b396712d35f7163b86162d0b588328c3ce20c7504065971610022071139887ba42dd21e291d565c716104615b10bdc587167c9a0ae2a0e2c5dc42d465ac50512825143c8a0ae30f048260c2b7a2b90ad62c5dc42d460aa50f82822143c1234c905715f31614f2) (ReplayFast.packedGroup 6 0x28572d5a531761ae2097104a8856c414f2792d06675617690ba0d0d2732521761a1a4c353722950d2c0bb0c010ad68794c915a16a505d285e943f4a086505138789c182e16170eeb8273c3b9e0c6f0537825bc1ade0cef05778360411da1eed22d682b642c6a719cb4cec2ea41ad9499d914485dc2e33b0d3f20ce825dac33b15e51ab45067619f2576d04d79ebb42fd2469d2b4edc294dc8a7a4ca34ec28341a1a1e0d0ed785ebc983a629ca94ecc98418e5629daf8e85a8c4a42521d0571856f413fa08fd04c785d64d13a2291238e5a2762f56086b06a98234c18e61f5304159f312be3b177d0ee1830b441e21ff51ee487eea8e3b0aa30b518318c2dc615bd04c18221410c609fd047e8263c2eb217850aec829e4cb8a0c053f0e87dac2e360d8704b89c4942b627bc506a75f87612b6163b05f49885419d60c1b0f8d824ec3b2209710552832442b620b44a90ec5dc4140e34210fb583024145a3d9ea60ec5a8cdc8a1e15068a8948412a60b530fa98334c3c7e163f06a985d4c11a60ad3043f824ac3e56158b0525829fc126a0b3f046a87a54127e1e7f06bf85dfc11fe0cff057f85bfc3dfe09ff0aff877fc17fe17ff0fff9bbb415c616e30ade8260c2e7e40b5045f5bbb61a26177d0ee187cfc197e179d053e5ebb616e20aa3060787d64a15a6e4504a982d4c3ea670a506a985d4c11a61e0d068a8282c171609cb0b6582acc10d622912d5a92cb42d5a0a490649820b4818a0862abb6c5654ef5a0a0d068694db4e2520c0f39b6c7d64a159536d85d09b9143c2a0d1504a987d4c19a61e3f0b1f8354c11a60ad305e98562c14961695049a824fc167e1f7f05bf825fc2cfe0c7f0fdf85efc177e15bf0edf826fc3d7e16bf055f911b498da17e9040887b84187d4c6d86079135415520c29051f511b62ee2085b062d87dac19d6169b060d87c6c3b2232911ac0825c2df5b0953237287d4aef5b7129060787d64a15a7badb7228254c16a61f5306a985d4c11a609cb0b6582acc10d60805053c88a4493aa2070a2d6c2f54106a09af056c825dce2520c0f345687d64131e50ad372295814c4f209530fa98354c11a60c730bb98282c10d6229132568a2e42c7a28dd053c830a4b56a1e990474592b6154616e3043185e14b56968ada73c9aee2915b6f1531965c2b64d4e1f54a856c5fa4fea960ad840087904b6597f2d840082a8c3c82094106a087e543f6a161d1c705ecb667521e94ad96c350417296b2d861487fa2965b0b71055182d345e91632dafc697734141a0ad93a96833e4b329752d867c938b2aa5b17110fe8859028a5b1db111805e4b63eb2592d855182014b56a0c2918e8828e41b0a15e9043187b8c51b94e2d8bb885a8cb45a1df905fc832bcf0695a2d8ad685a8c985a0803060182d8c2cce0ca30f0689144173d4c2dbbe687a9c123e1e0d0b4f9e0b6804a09fb05fd87dac3bd6171b0af5900b618020d7104b882f449f9b09b10b205df361802177139e6825841ac232270f485af3617aa6920a5e6c29e4962973cd8f0694134f84a161ea1e6c2b8cfb8a1e08aee6d873413ee1677047b9009416ee0ce70663833e42d1a35e0a4e6c21acc66971cd8fb282f841aa961cdab668769c2b2e092f062f85b7ced9b504d068f55b36e59a0af90fe385f9c185e1f2f2566d41343f9d72cda46682634154e0c97049b821bc16be44cd0b1a9aad4f49a5110a266db914d56a70a50b1a94442919b5f4d0ba385d9c3dae09b72826820dabe9b524d31a685f1c17ce15cf0517822bc969a7a4d0b1a95442969b6e450b1a9c294aa21634db52682b642c6a514d2aa68599cea9b3227341a55536573615fd06338215c11de0d5f3fc69c536e14a6e44a8a6d7934128e08573f26d41341a2d5e4db4908ae6c2bfa0c6704778357c61b67a4db2a287f14e5c96a4d858b833e42d1a5994a926c2f54e09a0ad934909313414ae604ca626c30042ee269213026859443ca20b170b4699f942ce1704d841a95442a09b0cf9349258136106a79213fc6d035461b55f8d8ad685a8c3e6a5a0d0afe82d8c2ec60c670b338215c14ae09b70f97823bc1abe16df0fb683434ac1a4e0d05ea820d481aa0c1f22ac827dc174215a137228254c16a61f53067c898e48fca0d530ba98234c5cae315705058272c2f660ab304358206c18366225114887dac19d60b9f05cd85cec3d76508d0fac85d64111e33050527542362ee20aa326868e8041212094d0f0482ab419221ecd0ae6900d410c60acf0482821e463a20c25052785a1411fa6aa138ac534362ee21d89142b877343c120aad0ff082934821a15890ffc829e440e1410d84e882394c54a5ab5044753836986a6e4504fb5583613ee40d5353a87f14fd695a0da012827ec3bf60bfb0fb585bac3bd6081b0b8d8281c133615eb340682be43f8e17e706179ead2d01b0aa332fa879b412da1dfd0bfe8219c14ce1f97062b822bc16be1ef7068694fd4dc8a0953056c9ca94cc6953f5befa98fd617aa08353c725f7d6dbea0ad92afa5b7d614ca38dd1c3082a52abeb72a5040f597d6adea098d05538325c126e086f062f823dc1a1a4ef5353a82f143f8a6014a77adb914d56a4c34ab7ac200416e24cf50bc887e4414a21df104a382f9c3d2e0d0d2d1a8785c15b272a4a67ad13d410c21e470be39ead289eb48f50ed38565c125e7ab4a47adc1d41ab21fc50ae29add42d4e0a970fbb834343eb21759365a8783c3b1e0bd531a25add61a1a63b52c3a87d642eb2497525da9b914986a0bd5041a9a484aa222aad048b85b9c660a09e6a4bac2004d4ea16c90f6485d1c2ece1ed705ab82ba42ce608d30ee5858d44dca53610beb5a9d68d6a44750b1a9e164986a793532d285f2c10560d5304698272c1566213ca23ac20d414ca5cb4ac3ac59dc198e0ce73e325c1d6ff6a167706638339cf5697fb5868691ed42d4e0a9705179b2d417aa7314a3dac33e415b263b52eda92ed62e8e17670f6b9f192c76b1627050b8573cf8c95db5860085dc4fd6a6e45261a82f54106a69212a88946d42ca2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5813851394132d02747e3045982acc1aa608d3063987d4c1056504d27f1c775c12de0cef3d7159f8e2d4a504ca3f1dff14f7c709cf06378a582d7c71f5337228dd32e7c70c010ad682b243b920bc90be487f24168e1f4705b387d9c13ae0bd7069b822dc2b6e5ae30ee285f1452c208b305598354c11a60c730fa9820ac48627ae3b72290d12b5c70d573e9185d5cb8c616a330b187fe4110a0a7933b18948415c678e30fb58311cc04978e38b8d878ec1b0e5563046b926743d360ceb041d9c09415ae2c870f4295d8e40e26e44b3b1c5d6411ae65150fb58206c16b61e3b06c39558c2d0e09870675877ac15b6159b173c5558e2d460ae31f2682b6c3db60ceb04f587a6c2c8e41c4b0b1c5dc42d460aa52112878ec12760d3b0fb5833ac2dd6169b0fbd82a1c2eb6089b0f8c85c642b7a17e121e65718e2ee21685051290e8c2eb208d70f2282514bf460a8704c387dac3bd60b5b0acd8c4042e315fa38b5182b8c2b7a1f1905ad85d6c3eb61f6b0675827ac2d360c47049d87e1c838943a3853c82a8c2d4625212b519b9143ea6207104698281410d60863068982b8c2b7a1f1905ad85d6c3ed60ceb0b4d87c6c933956a3aa5187dac16b61f192d92856f415ae62a305029a092c5470aa30b5196c9415c60ad7068994a74f78954a38b4d87f6c2c760a8706239c71416e20aa3056b9ef14d04a53c3063983014140a0b9b0bcd8354c19d61deb045985eac1276084704048218c838a67c4be91dcdb43eb26e4504a987d4c19a60d53046982b4c2ee615f3050582dcc10d609f311489508c9c4616852d5a5388e154a1ff9053c83094e4461f6b0b8d835c412a251dcb911c2a8c3fb67025056b87a141b0a08d7043185b8cca2954238f1d834ec3ed616eb0b4d8226c93394823b02e85e9c172e0ab705b785dbcaf867602b7e1c576c3fb61ed90bdc55f0ece060cf90f0687c342b3e6325216a97b0c2ded53c385b885dc4154616a33de29a09418e60a0506028354c116617ab04048218c3b120d130f0482b8c2fc20ccd320257b0e6bc22f512ede8e5446912252116c8931542e361f1b0fb5833ac3f3615db0fed82e6c1af60b8728c187b6414f27b830b879850cdc8a6f430ffc828948506702504278333c2eb22c86b7a1c2dc415460aa50b4297f14199e5143042785d643d522c873de282814180a0c7306a9822cc1ae60cf305f985eac7da2080904f48f1749287086305c49a892a28742430ad65850e2b5a09530fa98354c11a60a0b04e5821ac45225f83055285a14bf8a0ccf2a2185d64109e4243ac418c124153a0983060e85f0c194554438bb882a8c40e20a0504318a9c43f9a1d890b5687824149a17e1320257e0e3ff20a2521419c094109e0ccf0bac8c742f707736d0fac8201417426e4510388254c3ea60cd306628354c11a60ad30519831cc2ee615f3050582dcc10d609f32f415460e2d4617833a0a85c14cba95e8385b887b64100a5ab5053c830a42d0a51dd04749c0943da20d0906678acb43fd14283860085dc42d461f0504428782415c608910f48914b459415883860085dc42d460aa504a28791415c61e0904c185f8457221e912a9689282ce070d590f1282c943e4a0cd9046c950d42e1e084f285697b543c1a6e45053c820141852159f04a9881c46912402d06a987a142e360c73066787dac11d208230b548c5e2ec070cf931fe85bdce4060d59066c96594f75a170eb901de00cdc8a1f5338528234c3fde49cd0acf8e54469120a35262a9cad2f0070c013d2687fbc146a315739b685c3c102267fd0fb585dac6dae2b3b05e88a8dacffb1771040d8766c2b220c910f04877443e0a2188b1fec2f54e3fa0c01041a87fbc62ae4559395a8206c14361f6b0b758db5c11362d50b8fec2a8c1ab2663d0b7b820d4dc8a09530fa98334c19b208d906a98234c15a6170f0427831cc2be60a0b0435827cc100a0c29053c88a4463a22071047485b642f0a1e99041c8e0a4d26950fda07e85c7ac1fb0d410b40503f619f2733d06869c1f42b3e7bbd0fe287d142b8a16f70fac85d642e1e084f3a3e9b9142b42176904a982d4c3ea64c3506a985d4c11a60bd50fea820d4122a164b04e5830cc2f6617f30559821ac7a0209110ff785bac8ab23157044d835c412e2531504a8828c4199e39e30b5c82ab415ea1db4ba3ed11d48d6a1fef051a9e164986a5c650fe29acf2e0fb7bbd0b7b87d642e1e5dbd261a9b914f49a1fef0408828d4fb7a0b90bddec5bdceb7a159f2ede930d4dc8a6545321a936f2fb7b3157262a576f617aa083526ded71543fdd75bdb2de930d4d67965bd85ea87f54106a75110ff79156462ae2aad3722858541742081b050d8254c16a61f530fb585bac1aa6175304698db5c11360bd304d985dcc2be60a0b04e585ecc16960ab305b9821ac12a20971298a88a4414620ccf043c82dc41546592d0f709d454101228570ee6881c417ea0a05295a5acf6dc8a24bd2e325ccf61ab21e250592924f4c9ba0b35053d859ec3cf61f6b0b75827ac2e36099b0f7598892927b159f0b069d8f4986a793524e68234c10564e352a1a5d8f617aa5a3d331ed50d4a15a0cd90b87568f618020b710bb8820d43fde5435066c9b9142e1e095305a987d4c19a60d530ba98234c15a617730af98282c139617b3055982dcc10d609f311489fb74d3ba171b0f8d8226c3ed60ceb0b7585dac2d360b9b050d8590417c20991064887824121209d10404856243b9a7810b4eec35c412a20a7928eed64b4100a0c2916dc5fb7618021e810f889cb743ed6081b048d85c6c13220d710ff085764186172dd85b885dc42d361f9b212e82dc43b120cb104049df542e9164dd8ad683434b0ba0bd5041a87fbca86a0cd9046c99f542e1e6e4504a982d4c3ea60d530ba98234c2ee615f305058272c2f660ab305b9821ac45227e5d04d887c443fca09710b8d87dac2fd61e5b0fbd9f4543d420c0d05b68208c2cd17e5d860082dc42ee24c5d0b8d8226c3ed616eb0bb585a6c1436164105f0826441922425d8f04824241012) (ReplayFast.packedGroup 6 0x5e2bb3659a62c100a6e4505fb9c96412a5462ba9158764417223291044885c44bb95522b86008206c18360a1b0fb5833ac2dd6176b0b4d8256c19b61f7b04fd82c1c150e0b9b044d8b6243bd216411902826c42e223d89116087df418b228f90b508afc2d7976dcb3ab252f2e13de73cb8b869262aa797088f0402827dcfb971f5933655772e17c24d44b6e5c2004e99270690f55826ac2b5608e906a985d4c11a60c2104a9835cc3de617ab0fb9877cc3c16168104a094772cd97170d34c59b91412a60b5306a985d4c3d56292d0f919d32483161722b665cd22472a24c5539525532e2b2a083539c59432c16ee0b0d0f819f512e1970b79063b5432e2dee08010b8689a74e14a3f39147487c8c2e4616030b819e2941ada0d5305218317413960b1504d6831943cca0a4d1e0885a043b121fc12ac587dd412f60d7b24a5c7dac19d6176b0b4d8306cf8c97e4b8b869d92abc971ea90f4289cc411d1764b9f9c9d322ac970b0d21a95992e2d627a4aa325c58d49d657a4b8648828b43b2217491b368206aa49708010f52826943f5e166f0b7787abc2e1a28e9058a5912ec0960d5304a985f2cdc8a6ee50b4582b4cf461604b844587aac2e461f2306a185c0c1ada0c2b0f6985b4cdc8a0a95064a87994bb49738b8fc985c34dd66438bac1c8a582fb170a7931ac5762e2fbe0cf91c989208aeb17605d0aef5562e3ba20bd126a25162ec0ba0966bcc5d6a2cec0650fcb4c5d1ad44285498ba0729b914d4e9518b8b8682b64a915418b85a987d4c2da61753046987b4c2d56086b0615998543d855a8b850683434904650fcb945c30042ee20d7105c887b0419124d44b645d8174107d4c8b841c955943e45548ba245858d4d115448b85e287f14e765588b864689482d11708d53f855222e2e060d032845c2a8c1286164319265fc2e2f6243b30feb99c2c124609792ca259c2e2f6e6dd5067c829e4154616a3046a9ee14d72673b32f798580cf7e67c533a88858542b426e4539c2989e4c3e6095305a987d4c19a608d706a985d4c11a60ad305058272c12660b4b04358292cdfe66fb306218328c2d1a0c3705418218c1a2615cd0bc28230c15c60aad04fa881c415ae09bd0526828c43ff209130bdc8ac241b0d6ff38551824d4196a0aad0ae682a0c10c57bf38b1b9344c151a0c37353a9b914e70a095305a98235c1aa61753050585fccc3e60ca306218d74463a21e850f5487764197161f38bb885c1cc70a0886af79c2dc4f1e61637268982a34186e6a7537228254c19a6353d06a982b4c122a164b05258fa442f6a09510b68835c410121d8935395e3ce16e27c533a88824542c2a15a137229ce14ac0a627904a982d4c3ea60cd30b698235c1aa61753046982b4c3da60a0b04e5828ac12560a6b049982d2c1ad6086b0525830acb8e64e730b718a2e42c7a1dbd0bab878143fc620710ba6882829ce70aa3043185e142e860d6d2d5a824a478656a738bb885c6c11361f6b0b7585a6c14365878ae39c2a8c2d466fb3049a9c1cc10c60d130ae685e1415c6727905495c1ce16e216e30f268a2e4155a163d1f615bece16e20aa30f7a877d42b9a1dcd0431820241662090518e85cece198a09c52bb1980528767159537598764c3f2655b3041a954caab67080105b891ccc106a569d0fc882944182e0c9704cb82e5c2cae5a352fa65bace106a78b2a759c2a4411fa3c393359c56b43cb60cdb065d82eec12b209953a0285d7412d142b38551998541a861e4306b68218c1a9a0a052c8a512cebaa60aa2bc59deccc9e6655332b4e97ccc10c21e47055390ccc2f4d5f33aa9991cccad394f338bc88251c192e6b3305cb51ccec4a617a6bd99c5f1c17ce569cb599d54cc8666605d31298595cad39433384bc8a3a415b255d31a1c85e848a65553385a382d9cad394533840082dc4aba60b010630829842cc21e610513824043de24f3505939e8cc3e4e74d30b1a910caf46735e93a1987c8c2e460943308a835b42f5616650b0e8354c17161794ba19c2a8c3d563ae90ad5510ce1546162505bc8571ce9921eab0ad58354c11a61e33067982fcc2f561dcb1080826b43d5a1ec706a682a4411fa08630ec8857342e260c93040d85cc42d721f6b3cf25574e10020b71055195a743f220851062882944182e16f12d1a8345ca9a617173a6982de42bce74c90f55856ac1aa608d305f982b2c2f561dcb0f5692314105a1713064982ae2e9a747e531a95534e6bd24f5304a1835b42cca0b150b7a87ab413961dcb06a98234c2f566115111253d4e154617230f55856ac1aa608d306a585eac3b9615f51a74826b2c6a70c8d3ea950d4e2c9a5952bea9cd22480595d5386a18790cbc294d539f9c9f51449d2172304e588984c229595384d68772c11a615ab2a725454e1546665304318590c2b9a0aad2729c772c11a656538ad585c8acca717ab04358354c11a61eab2e2c9c94e1056536511125894ec0ba1e66a129d18542e457c53ae329464c93996c53b5c98202298a74475041a9c532a8a71e0d0686858dce7c60c36ac29c22b4139631dd3829c354c12a66e44b029c2a8c2f461fa314b057e4e10c209470ba387f1c2c4e16a70ed38299cb727296135c9c22cc15660d530469831cc11161f53041594c4adb27799332c9941343c1a08a6b2c9c78341a1a161ebcc9c78342f5d59938ee28a584c326719385599464e494a6e44b0c9c5f14f2114193b02e877142f8a6e9385469a24c10c209470ba387f1c2c4e16a70ed38299c2e4e2961045982acc1aa608d306398222c3ea6082b06639af341a1a6e451eee5a24ef84a16a505138305c3bae096f0677876bcf7c608b305598354c11a60c73044587d4c10564b1384bb83434a6276e4531fa8f77286270c01042083104151a5994a689c30043e6a088d39f1981743e9208c90ee285f14c2260c412cca5844e18020b71260987e0410c209470ba387f1c2c4e16a70ed38299c101208b305598354c11a60c730fa9820acd8277ae31fe85304ea82609773c165504ecfc6581334098305ca099)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1676bd83c771452c25307041a909ec2ced5307841a909eca37670cb2e83c339ca40d6d07860085dc412c20d61045398354106a59bb0f488286c2dd6089b330385c9c191a72070ee3859e4a37629613f255981eb7f61dc50be29681ebf260cc6b503c3324e14a42b4b903c2de4e37552078bd891dec15be73fb04cf820d4880e0b0d058f94354d7f54407a86a966ecd7f60b1f2dfd87d243b8a29610559946ec11a608cf23f28312c2b620a711f488254499355bfbb8529a5ead7f70c8d2ed5978eae7f7090d31fd54fee12f2587ab1fdc20d4b376507b327d9d7ece14a41fabafdc7b143b8a2961045982acc1aa608d30f55829ac10566c7b0b91507ee80ca24e911d48fce4f8f608d304e58572c158a0c7906998312c2e960d530ba9824d41316178b0b359e9ec3d2a6c7b3dbd8348ac9f708010b2682994f26a777b12749c294139615cb06a985d4c162a098b0bc5999eaeef71dc53bdd55dee9e6a7b2d219a51dee2cf26a7abdbdc200416e2557b041082cc43f1216810f7a879041a8209e50bca858741ad9557b8400857d43bea321105109bcead2f70801053289b94f26a0b1504e5828841aa616810425825047d225a34b33dc2b9414425f3abd3dd4c9498f622bcb53dd96ec2e1a0835213d961ec2eed427ba41d95a72f8f723a91f9c921ead8f70943263dc35b415461643308a8218c3c7a3948ac3dd8eec52c253baa43dc7c8cc22a1722a83dc5eac18d60d530f698272c3d66296112745deee1192296104598354c13961eab0b2687c8ca1ca08aca9ddca8f49aa563bb855987acc11a61ed3041588894aca60c6b308a596ee11ea170d34dd98aeab3770835325d5a6ee106a7abb325d5c6ee2b620970a8ddc22cc15661eb306a98234c3da61eab0415831ac3e4644b30b915eaee13ee6eb30ad082e843e9208c91d0058aee106a438b365d5f2ee2e3e5cbb8646902ead977569d2b75902ec191a0b76b25dde2ec52c272e4bc5dc22cc15660d5304698222c3ea6082b1dce502eebb5666ab381d57cee3d2a6f3bb05685a029e77703b04ee8569c132e1f370f17879bc10be0adf0f6f94354e53617ef2f1d8577cc0ba1dc50be28a58411660ab306a98234c18e61f5304159f8ec1a1a6b93057b5f8eed8260b1eaf1dde0ec161a0b1f1a448e544f8c9663b855185934ac962961045982acc3d660d53046987b4c139622252b299c94c18d608ad048185c4c6921783b8b3c82bdc8766483b8be296e4ae0770b7105519d36c3fe20bc70ef385b5c3d9e162f069785cbc13e215a3056c9ca6cf84a0bcf0557820d43f26170d3a6987f3c2c9a0a6522ed825e414ed45db853b9e76e9db60d53044587aac152a0b150f919b914174230e90581924929db70953042582b2c2f966e451f488e864dbea0a95045689b9416062103041685f141ada16e51b565d36e15467b5b0efe85ff4174608670fcb8777c15b2729b3e128207c3fbe1f930b8695d6ce9a61f1eabadce3744b7a651b0b255ed6e16e20aa3372d856343b1a0ca7044b878dc3f5e1f9f0b2f82b64f84a729b0faf857bc3f26170d041a822b413960d5304a985f2c74326e450fbb5b96e1546585b0aee82f74134e1e97066f82b64e5367c2505f78277c106a1f930b869d34c1a3e164d05328d98444126053198482e2ab0b760eb056c9f094f5d61f93394d90e6c2e1a74d33bcd95a6caa35779b840082dc43e020c610f3082c9c124e0835279a87714bb35639b8fd082a5287370d4706b39546abb37080105b895a6c8a360c610f3082c9c124e08350b2682994172a178b0fc585d4c11a60c8b2b299c94c18ba0b14ab4dc200416e21f91052885bc43c2e4c9b068b5ca6e18021e3505c8936acd1560be127e6825c299370aa3041a8593414ca2a7d0eda877142c961e4b06a985d4c15960aab0bd58322c2b9609ab2c72822b42e460b150b89820b42dca09c2a58ddd3243d5609ab06a985d4c17e617cb0bd5859ac85660ab8aa8ddd34c8a35651b99848a5828a3747eb0fa4823143b8a17c514b0822cc19660ab30f598354c2ea608d30f69831cc1116164b0f55824cc2fe61f530625820ac18d63e91040085c34bfd6701b0f64857241a021731045c8335c2b6247e504b85c06e154653130f9185c8c96ca0b76aff5c20043d4a09a50ad78df843e5a64e4a3f5d0facd3d61e7704bc94facf6561eaea9f5c5654106a524aa1f5c20dc2e1a75eb04ab825e4612975eb8ad58234c3b9616352e2a89b942fad69ebbf75825e42e1a498b21d99ecac13dd7eeb8b3c85c3416ee56eb3d95835daadd708350b268fce4a9c97aebb1758595ce9a641930b7782edcd9d562eba3998799c3b8a17c528755b3aee9d60a7932755d3aee9a641930afb593aef756605d247583434e9a60c9ea475d0eccf6560a1ea875de0b4dd2560eb8bd382e5c156e0b6f37d583564194a1e252a1a8236419b2084f0b87975ac2fbe798b0ee28a58448026be2aeb5c7e4c12f215d90402830a42e1a0b710551926acc4d6171f0f818889411a60ab30f05821acb56a31d10bc282e14199e08630404856c42dc6090904b88cb049029626bb1a985c6c3ed615db0fed87b64c2b2506b0667876ac2b623f09056985aa43ce608e8a835dd3242e460ccf062194092bf570c7304745beae2dee69ab0bef9a6a4f31647ab8ee29eeae2f8a296135d5c22cc15660d530469831cc3ea67dab84159eb8abb57081b1508931529b57176b1f7887dac136216b1040d85c6ce51569abaede9eaaa93571dc50be28a58411660ab306a98234c18e61f5304159eb8c2ded66ab85438c54460c17aab8b869ecac3fde52ab2b4e85bdaa5571dc50be28a584f9576b930b7b572aea99653cb259585c3c100a16f70fac830a42e1a70aab455c5c6c48fa089ab855daf8cd7266bcb04698333c3c161ecb0ee5821ac16f20c252ede92752f6570a352e2a56cae3d5641e50ad552cae2c6a22973a95835dc2e1a1fb70402971542c4a46b8ba95dcf2c2e1a692b0b078283c47ce492ab495c2014fb95492bb665858941a4a0b792f15918ac53f1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179eaf5bd81742cad6eb7ad5b820da9d6f0801041082cc2ad6f605d0b7759ade15920ab7302e82edab56f080106a3878041a02164d3c9a826b43b9608d30ee98c2541af20979053298e6a896f507b345b962de12f20956b45bc2a8c3e4617230b218340c10c540b786338215ca7f65586b79bc2dc4f66e0bf10bf88219c876608c6bd9bc2dc415466b57206b9835c12f255d70ff882be42df21ef90fe38779c2fce09cf0617878bc1a5e172f0f97827c42b465897137287ab43f9e5c372d1b9b91454da59650fac9565c2fed5a3784a985b4c1aa61ed3044587aac185653970b91570de105e40370bd09b91412a60b5306468354c2ea640bb0b6582de4105a604b0f27500de2f6251a506469af5c11160d530565820b481760b7932258793ad7af080115fc82a54192a25690f32835b42d021fcb155e85d4c2d9555d7840082a8c91ae1dfd0bfe87ff417461f9705d6821b46e8a25bd0f55826ac2b561dab05d58354c2ea608d3056987b4c12a616330ef98772c2d161f333722826b4468a0a9505a6879942d021ed114de85b14187148d7bc598225cb12e2d6cb06bd9d5cdead40d784eb834dc2b6e5532b7abc777c172e0d2f0b2f97ccaceaf5a67211398174155e43b2b5abdee5cfaae4d5729abc275c1a5e605d05575f55e1802178122c587e9a9aaf0d573aabd155c2ede6557b02e87bba8aaf75870eef82f7c172e179705978597c3cbe0adf0bef9211c475270a5283d9273449d22ee904698272c2b96094b0ba58354c2ea6098b0bc5834acddce080105518593414ca7cb532d287a5460d2577b30569db9c2d020b3d069e83384104215e52a088218c1ada174305fa5ee5e11ce6d970f7b87ddc14ee5d96a9cbc250c2dea0d6d0b3282c52bb2f708731fd5b65e3dee0a770fbb9561aab2f09790b1a8b66c452e58970f5687b34952e0d53050587aac64a217230bac82d0c151e1e4f0548823f416f20c453f1487642952f15ad04a985f2cdc8a34691536835b42eb20a1d054783074152208fd05ae8c8e2b12f09cb06a98254c2f966e451d0c5825e82ce6767360b8337c3d3e50270fc982434106a471785b8833dc12f2761705a69145c1aa6088b04e587aac3d5a17230ee685bd410127193064a5145e10020b7104a9822ccdc8a08090ee687ab43b9608d3054583254c33a0a94bb0bc2004135a09cb0ae58772c1aa6175304698254c2f160a8b372288824c33a0c94b60bd4f9c3b261f93066282714178a1fc532d38777c17be0adf0acf85f7c452220713cc585eac141a168d041a8354c4d3a171f04458593414ca433532d254f9ee5ce1ddf05ef82b7c2b3e4ae70bef820d43c1a4065127488ea4e14a2ee904698572c129617530bc5834acedce6ee78b8f93b9e2d1a5d8abb73c20042c9a0a6532d29fcb42d0215e5058a52b9e121a4586b973db39c844e605d0bcf87834876615f6b673c248cc9ce1ef727839481ac9cf0b713bb38767c121a5d650f55856ac1aa608d304598772c106a1ead248a826b2eecf5587048690ecacecf0b710551856343b1a178d0b2f82a7cb4ce090d0fc982ab42b961dcb0ba98234c2f161f7704bc9394c444a094319d2858741a3a08350eca5059e16e20aa3047a9099c2b1a1d8d0b2f9699c3f266a670fbb5699ec0ba1f5eb533c20d42e1a16ad27929c14c1395426785519789c974e09dd0aee8777417ba17dd066f85b7c2f1e50270fc99609c19ee175904bc902ec16f21f4f1e2e91e9c15e634bd372251e9e3d523c5d0b748eae419e54ba7b6d38777c15be5bc70bef833e4ac8e16f6b6d3d669c3f260bc50fe29969ec0ba42273cd3dcecc2bed59a7855192a9c3bfa0bad04368313c844e09230f7b85d6412f208350b86975943d560d5304a99b9147f794aa7ade39c11cc0ba164f364585d642bbe78c70fdc8589416f216cf0f4287aa4154656c73e939b91412a60b530fa985b4c40e20d530ba98234c3da60a05063982bcc16e6086b0615823a413d20863049493042fa4f0b71164382814180a08093c938354c18e67bc4bc93c2dc415460d73067982fcc2f563ed104f49250c2b315e2785519f09cc04e15fd0efe85ff43dbe1ddf211387e4ce04e0a0d0646896f43e3d4227b02e87f7af84f0aa304ee8577417ba0cdf0b6f9409c3f2670272c13c2834191a37e5068f5c09e838e40baa813d817413bd6027ade395f1c17be0adf0bef82a3419f26a46abe3d8174e08e4ec706469af1ab78f1f932ac35af1ef38e1d930fc982f143f8a4dc705ef82b7cf31617dea6e3d8174d91615df205d9cecc73a179c7aac39c11cbd8e15df041f85f7cf18e41c78b1282de48c955ec7b0639817415bd4ec7864f83434876556c7845982acc1aa608d3063987d4c10567ae30bac8593c2c6a3d010b7582bacc68a081b0fb582a4411fa66b2bc63c5ec481760a0d21d9820d43b8a427ab063c5dc42d4678472da3877e417f21dcf0597832bc3ca67b47867c9d752b68f15ad0b51833e4ac8e1e53302e877142f8a2961045982acc1aa608d306398222c3ea6082b372385fb410060c030b3382e7c151a245106515b91eec8e6d9329895d91e15b26d86ab23c2f7c3f4e176f0acf9511cf70d6a47bcc59a6a4150e1e8704c387dac2dd61deb0b8d82bac2b366224aa23c33243cf217a12ba25e11e2f2e1f17067c90c4a908f0ce73823c5ec41aae5b8705ef87e9c165e176f0f2f82b7c2fbe159f067c9ee1e151a40baadc3c23dca86a1677057b857dc19f21e5304fb85ddcdb0f4d1320c95361ec0ba08debac3d81742bed55878b869b41ced0d4587841a9821c2ded5987a1d982bdad30f364d06005261ea40e08a528c3c27f4140e09070fb5877ac2ed6169b2ef25da1ea90e7a870ee290e2a8d0f253905515ea1e87660976ad43c5c8ccc2a1f22a543c240cdb097287855182acc3d6608d30f699594c444a725306358a4e2a90f5887041a9821c1aad7887864692672b10f4087041a9821c11ed7087841a9a81cb375608784bc909ea810f7b07338390eccba0e4f078fdc9c32c106a7e4ab383c20d4ad3a) (ReplayFast.packedGroup 6 0x57af0f478a8243e060805264587c8cbc96511ebd8fc56b4137a09fd06be8a3e4193a15d90402830a4d8725e4b04a75347e16f22a0904a782014bc95451f947082c52f23f09790f3b5647ec23e1e270b0b829bcdc9d511facf287aaac23f7d8b2b0f97fbafc3f0b7105518a15c192657d504045587e8c3e498b047b5187ef91e6a1f21f78331ad43f1fd53b1a9ac3c19ce40e53e0f5087ed7ee1f22be0fd0ad4921d5c1f85fd88004d03d4c1f8f438d484150e09870fb5877ac103660e4b40fc27ec3bf61f6b0b758206c133672a4bff7c7f54d29d5fef8bb885a8ce7de1f8d0626823dcd7de090f0fac9563ad7df0811222c92792e7df63ef06639f3bac7df7cef21f7d123cf89d7defbe7782f1c2fce16d704eb8273c3c5e0d2f0f9794d5ca5de72ef0aca829dc12f25aef0fea9a53c12a6229706a99c4a4141617f70fac8c942b5df3c253577c7d64a5c217f6b977ded3c179d52ef85ea878d4de6e0bcebe77c56b42d46676f0af6877b417da1fdd041e8569c3b2e1f37056f9d62c12466f6f05ea878d4de6e17eeb7b7dddbc930e17eebbb7c845ca40a09fcb3b7c3004e2de084106208791c2ece1797052b9a5bcf2de456f0aca90a3caade09790673555be19ce1fd524a7515beb2de0916bcb7d81743cad596faecb9a6dad2df0bd50f1a9083ae2df080105b89cebc2e020c610b3082d1c144e17a7063391ccc164e4a6f05ea878d4b3ed4a6fb137967dc106a0926b137c231c12f268ab114b9c4a4158e1f59243782de42b8e0c2904029febce991486fb1a987c9c1852080535bb9febe3fd25faf9528826aadf5f0b4310808db44aca557af8ad69c56411fa738504a2827f42eba3766b9d7d92bc17be0ab70b5b85dbc2e3e4caf04919d6becb5e474f221a596be2ee216f704bc90ecc3fde72af0acf85ec4f9760c8d0b1283494b956081105c88c55ccc960c1b0f04833ac3ba20b9b18e25cabef8a67caf2a279b914f0b17caf8fea94794df5a54cea657d3b9c2fbd74af8ff7820d4eaad64af8ad6928bccd6e70af305782074caad70af8ad687fb4d91560afad1792d3cc0ba15f721d98287c3c6a17b1114b9c4a4191e1f5939b69af8cdc8a0ba104698254c19a60b7304798782c10d60d530569828cc18e615f304f98b95c10361f6b05b882014a3ba5ab5061487b442d0a08e906849c564aa2a6b2cad17d2d3cc0ba7d8aa517c2004124674cf056485b243d9209c90eeb826dc106e58b73217c2a8c11aa163504ab85ec4452e71cf2ce785654e2520b570fac823a418e60a730b39879cc1aa61753046982b4c109617ab0fb98232c3b9649cd0ed5824d4997276350b0a87c8c10321ee338fb5673e2fae08351f9c912dae39f0a3723f288a5c981e0c8d3903858941a4a0cd7396785f5c8c9608352e5287d5c2eb208e8b967c8f9ce2522e5705ab948ac3eb208052f2587d5ae99f08d522675533edf1e74f6b267c5f54de6d44cfb72792d3c2c6a68cfa3a796d3c13ee0d7705bb9ce3c2f62490f114b9513ce25217770646972aa8e9f15953da7c20d4de6d5b4f84bc9b53ce29d4b4f8600856b43b920bc90be487f243b6e4a0eb6a7c56b4b29e1f6d0b769953e8ab272b52d548286ab29f494f2c875a53edc8a7634a4a7d863cec69714fa0a78307c106a40b6a0a7d8e3c8766668f3b075b93e180215ad0bd287e94103a0aef04bb825e42c6a43b304d79813c131e17593e27d9a3c8a1d5c4f842d9252c18b54c4f8feb820d4c41d544f84a987d4c2da60d53046987b4c3d56086b0615921eac09f08fd05489a2b4fcf26aa0b7c7c2004cf1e0ae5041090c3acf1f1fd52f1a8273415ca4065049a9f43ae71f1e3504fb94d62c71f0c010ad687724179217c90fe49283aeb1f64b906bb5563e12f26be335c98234c3c161ecb0ee5821ac8faa618fb3479b912831f09cb0ee58354c11a617ab0ad595a3e8d0e7252b347c254c3ea616d306a98234c3da61eab0435830acb50d428f8aca92c3af91f588f05d398354198e0979297b9143c891f1f590bac98c62b11f15ad0b5192c3c3fba083d061e8765c2cc60963286a99c3c3e4a08a5188b59c3e4c7209fd049285c94c0096b0f84bc9262a961f6d0f04bc8339ca86a5358a187d83f416297d0f846985d2c13e96d0fbc8782b6419ce52f73ad29143edc8a698abc87c2b64b21f17b1297b9243e452e2e5738949d83c3f6e64b90b129c32c100a6ab8bb07db914d3161f450fac85d64940a09093a145283e19da09ed2a458355ac41f6f370feb5083ede6e0916be07c7fdc2d1e08fd2ccc5303eb9760a36ba07c2d0415c1540f8aca9bcdc7e726eb6bc07dbcdc3c2d580f855187d2c3d567b770f9185c8c3f5609e30b8985d4c3e9a16cb05819422c105947f7add29b31444c24bf6b5fbd1a1ca6c94bf785518222c3e9609cb0f55826b43e4609e30fa682c0c156a0d6d0b7282c52f3ef16791904567de10021701379b8249ae3ef0aa304318590c4f8141f7b88a82a8afdef0aa30f9185c8c1a062708bb7bc2a8c2cda15dd05ee85f74a04e1f93233b9cddc17dd52f784a987d4c1aa608d304e587aac10d67b76ba7bd5b94df5a51e53772513de19e60af306a985d4c13961eab0fd59eddac1ef0aa3060c87fa417c6173cb7bbd6caccf4a09cb0f9185c8c1aa65b76bdbbd094c3e455b77858192a1ad6ef1723244587c8ae6ef0aa30b36857742fba50273cbb833dadaef088b04e587aac152a09ad055a87c8af2ef0979056c878d4452e567720bb9b914eced417784a98354c2ee628dd333b539de2ee628dcbb3bdc4a4dba156778fac999dee2520d0ea33bc565480ee1fb90f92820d42e1a78770be29814c11660ab306a98234c19ee0c73044587d4c876d7877867b85ec48b6e1f59146e9ad84e0a61772a03bd76dc3b8a17c53029822cc15660d530469831cc11161f53041a85c34876e0cf6a9dbc593414ca2208a1dbdb91474ba355caedbc5c34106a27e5068f85ec48e2e79b6a2dbd825c1a1d79b7ae5d87a7ab36f605d0b575a6de2f221e470bb385f9c152e0c572de35fadef18e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdec18b268299410020b71331d831843cc20b9505c585e2c3f160d530ba98234c2f5609ab2b4776b0610020b71055182204190217910fc88314414a2094705f38305c192e0997042b82b65d182e4c10b269063c99360a65045685734cca6313949a0793063c2e1e35114b8239ce2520ae70f81830a49915e8c185ea820d411ce1fd559a09ae236183080105b8a050411020c810bc887e4410a20c5105288251c16ce0be7060b8325c3d2e099705cb87e5c10ae08f10b7897adc1246e34105eaaad04f69e1e16d5a0c565411ce1fd53c2cacd06122a1f0349a0d46fc2f69e341bc0785654831e09ad0f56829343c9a1e35056c9707c983e21171c009184447ce47f7055185a8cb01e315706a982fcc2f56086306898324c2e260ae3055c9fd442c2615e706928304c2e0a6c38c0a0c2a8ce07ef4410f36825b43b46086705338315c2b6e08af067782d7c3dbe1ddf21138dd1412461eab0ad58354c11a609530ee5bb104135a164d040f830d584826e450f7b7090615b21ef7114b94d843e1e1f591b7e7b10617aa1ef7056ca3106106a7feefa20c20059f020a81056485b243d9209c906a385d1c2ece1ed70eeb824dc2e6e1f37055b878041a0217ad063699adc1246df812a0785f5ce3ca7b3eefc0c2f5415b20835376f85f5b9f0376ff3eaba48058c0217970b5b82cbc16de176f0f2f8337c15be17df69c082f556702f3813e298567be7030a8d287e6ce06146a74aee9c0e9805dd020d59287e950d57d020a8d0acf9d1f4d7266e45066c8254c16a61f53066985b4c2e1e0d530ba98234c15a61ed30639857cc141609cb0bd98202c10d609f30615b060446ae0a1d6040835b383030b9d06b6858a51601be81a61a82a34d67a159ef740c33e44dc667e1345589b04d35250fd05468567dcc02e3010b7b9b914f8a6095305a987d4c19a616d3048a8b66c62ae2e5706a985d4c11a60ad30f698206c18360c730af98282c13960a2b0bd98202c1566086b04f9830ac3ed60ceb0f2d8256c19b60c470f5d85bec2b5af701060e82874113a0a9d06b6b3c042e1ec0818fac830a4b56a08e93f0f8a15c175215a9194673c06102270ad054c7dc062b5a0b9d04ae835b42d0609290f8e858f51602170f04088226415320be905129b79316031f59047485a0cb56a274925e678c0616e217710ad6820a42dee6e453e298254c3ea616d3048a8c55c5cae455906a98234c3da6081b060d8272c14560ab3061587dac19d617eb05dd85cec3d7662b50b4e88d5c173a175d04ae82d741ada44050f04824243fc208090ee682ab4149a1f550b1e85a0c3e39e601ba3e85bdb4c037b4f0ff771807d40215d705eb82cdc116ed20126277a806a04e605d2b5b966dc9b0e65ff6900c30d5c401920185a391ccbc40367ff3fff9409ceb164733302e95adcf2de1eef0afb997fc15b22297131c918445b3626c13e248323c3eb26be304698b95c3c16081b0fb58256c3bd257af0b2785764100a5ab518e885a14987216cebfffc2d1c3ece0bd7045b832dcafff0ad925a759ffe3e4a08a50b1290ffc168e1f6705eb822dc196e4b4ea1ffd409ceb16605d2b5b9e5bc3dde45ff32ffded3c143d45ff85bc8e7442d9e536106478b95c3eb2080506148206cbc961f6b38ac8593aedff09233e7f829b413ba09a70ed38565c116e092f04b78317cedee0cdebe7fc5ec410020b71385f87c0410c20a610b308791c168e17c7051382a9c2b4e17a70480833c43de2497f2cfb85654118e418f0f56826b43c9a0ad90f1a88a5c89ee47f7055185a8cb01e536106a982b1c2f561f5904318344c19262e9732df525fe15460bd53f5f87c94114a0b7904638571c831e1f0328df8889411a616f30f65822ac10d61e6b05b5884043d8e5bbf0fea951fc3d461e4d31b2551fe154608630f218361416461eab06a9878cc17e6084b0be585cc47d2216b905d4835b42cfa36a50596825942b695bbf855185a8c168659bf28a98218c2c9a0b2d068983614124e0a93043e996fe422e4c1f1780827f2b37f1e4d1d24858f411fa5186a8dfc792c2ea609ab0f915fafe106a0927056c898e4452e2e5729b08231c10360ac70fb58256c3bd257af0f6387c0c3e4622250f55826ac11a60d530ba985bcc3de61df3108085b64979970bf840096cfc3d4a09a505eb8573c3cde0b6f228f82f54ce7f08350f579ecfe15b275dead9fd14fc8e9e1fef0b7b90394831e0a3526ef9b914f0b26d770f56826b41aa62b44a29fc2b64847e5c3f389f835bce47d713fb71f904fc97960d76a09fc30d4b23e6b0f0b3b5b8fe2b5a16a30fee820f43ec608e305d38765c2fde1e353bb75c8fe3b9e09af061a9d77a847f159539fd96f1ab87f0c010ad687724179217c90fe487d1c3ece15d7059b832dc941d703f8ad685a8c2fda1fed0afe82d8c2ec60c670b338295c136e08ef0b6f87db42dda0bdf36458248c13ee5ddf206a9b77abbbf4c53060f5b77e186a654ea6efc7f54deed75df84009fd7c2d921ec904e485d1c2ece1dd7049b878041a0217ad0636962dcddbf4c1f108b8255c70020b71046a9c4a45cae0b57040d87d643ed608e904ad831cc14e61de906a985d4caf5e0833067985cac2fa61f73069587d5cc1ee5d45186e85b82febf591f0b528589c142e086f3c8f9307c422e5c1f0f3b8e004b89e0c010ad6834b447ce47e538948b95c62ae080f040d8306c14361f590fb5833ac2dd6095b05dd87aec19f61de92bd787a3c9a3e7b1f145c85af42dfa28f905ae9b17c18aa1e5534c393854e39a1dc10f46835c2d8bf791f260f9713c422e5c1f0f3b8e004c93e15af0bb8856b42d4623e733f091f945cae536118ab8206c1836080f0fb5833ac3eb2095b05dd829ec17361ebb06bd8341c3bd257af0f479347cf63e7887145c82b8c2e6a16bd0b7e8a3e42eba0d5d334f9a61c13aa16d538e68324413267c58b34fc5dc42caa0a5510a490a7cd1b24b2537dc835143c11429f84218a824100a17752f25831c4df86094eb24fc845c3cee2e5729b08206c101e1f6b0fac8256c3bd2) (ReplayFast.packedGroup 6 0x1def0b1a9647bdf2317b141f0aee4410c21e4705a385f1c154e15a70bd38319c164e58130f336ee4707c299910eef82f7c3f4e0b970bcb82adc2d6e0d2f059782dbc2ede165f0f2f8337c15be171f0bef833e42d1a4ee70ee285f1452c208b305598354c11a60c730fa9820acf5c683e112186664707c2d71105578327c107e08df0faf87f7c2cae09df0aef85bbc2d5e1eef0f2b85edc12ce0bb77b4882294194a317cfb48c57dc15b247ab4548a8a44fb1673b34d488287cceae1e0d3f5b66a463c6a68ab31a9ac2442f3d8a918fdc858941a4a0b790b67af24545231f59064794894c12e0a1ede48c2dc4e7666bab7b888234c16e608f30f05821ad6122179f0646a124571220808c248c2614b56aef10dc48c2a8c180a0c2518e8836142c9e15e948488218b612383e10f06982bb2123ef110bf488d34d65a0a1f0bb0878d447ce522b05c87bc46191e8f1129128287b1e23159520b37dc463ea616733ed575c46180215ad41f08794d2fc2b511056487724179217c90fe487d1c16ce1f6704eb8575c17ae0d37045b832dc2b6e1db70676827b4186e0cf90b4682b64a8a60d572cc99522b6a2315ad0b51a0f84c0ba1f490464877142f8ae111730885fb410060c030bb18599c14ae089f067c85a345fdde11184ee8265c3e6e1e2f0f378217c3dbe2961045982acc1aa608d3063987d4c10569611bd7182bdbcc2317710b51b68443bf20bf90ee79ed1bb423c2117108a0f856422dc110ed3825bced99b211c1f087f1c139e4accf108c5f9c2b2edc10e108e0f842f220947060b9f933b823a4110b529ef8c11660ab306a98234c18e61f53041593f8c12eda411f7f0833e5402283e1056c9009413f61f6b0b8da4045a0225f932826bff83a0236d8736c964046180243650bb86804707c20a0d0b46bff862b5e08370f0f87c7db341efe1867ca0f8419ce402505bb85a34198e35e0cbf0c2634192e0937059b830bc10de0c5f05af9361c3b8a17c514b0822cc15660d530469831cc3ea6082b3d71823db07c31f350686b7b843f260bc50fe282094faae66b7490094d5dd3c20b670fb38575c17ae0d37059b822dc196e8a610b5b7a78793c25027066f72787a3c21ddf05cb82dbd43c1d1e1af5b9089cad6efee0d0f0ffb842cbe73b30b7b7fb86c0ba5a673cd377b8616e20aa365b087fc415f216f90afc82f1c3f8e1de70bf385b5c13ae1ecf04e7830bc2c5e1e2f069785cbc3e5e0af104f88268c2b46ab61056cb038414ee09796e70878d539c1dce1f270a7386179e164d2c4b9bcdc14ca08ad0be29e76cb46ec4e0f270dabbdaac2c4e1b722b83841aa617cb32d285a2c3d160ad30f69876ac12e61f230b7482c0c4205e0e186398222d3641c0e185ea829dc12f21fd5041a9d8d4d29e0bcf05d08254c452e0d5329b082f4c2ee6092b0f5585fdc2dc21f230fac828641606173cd5b0e2e84155dcb6185b882a8dbcc2098d0ac687634194e16a7044b82a5c3c6e0d37051787ebc18de1f9f042f8597c12be0d5f4ab0755866f6a0952cab0f658417aa48a10b3c87c0c15b22ea568b076586115af1612d33877142f8a58530fbb7c5862cf21f031dd2745863eee7fef041a9625c1159c16185ea878d4115a58970af777987e4c21dc56730829e42dedce61eb3082cdc9b0e0979047b75987ccc27d8acb30c5654ebbde66184919f55ccd6e9201302e82d9c3ece15d705eb822dc196e8a618adb95ffbe4c30b710551ac3043e9208c9066487b142f8af0610afe877f42ffa0867053387e5c18ae15b70457833bc16be1edf0eef8202415b208b306a98592c3d5637450fef8e374b98a081ef830fac852142ffa1056482d1c16ce0bd72cc98355bff430b7147d085e9c172e0ab705b79f2ac10118fa1840082dc50f42f3a10b6487b241a8e0d6777e061e862d4a1627050b8573c10de1e6f047785bbd17430ad932627ce862c6a4a116ed085e44128e0be7060b8325c10ae79210b2b7768616e2b1a15f50820d43faa5511056cba684bf266b8905d0856853342d9a10f238289d6d41d9a1b62982dc333430c671d007a686198e0ce704bb827dc573615f6d8d0c300415b281a10fc08599cea9a0966c0d0c2dc5dd42bea1855382024d72608f6f750f5a843c8e17c705138319d6d432b9b0f3375a8616e217710b518202451c208b3055985acc1aa608d3056982f4c18e60b8b0b258272c14d61f5304158762d99421df905fc8773c195e16af067c8794cf069cca1a5899ae4da942c4a106bb7528619ce09f70afb9707c8049c4a1b5c9820042c9a48470532822b4139a54110f4a907dc8a8a0b953a0787ed321430a6d0b368269c3d2e08b7062f8337cc0a60ad9045982acc1aa608d306398222c17161f537d9082f543c6a53b705f77ec8619ee8c413722a6c8670da16e8f590c2a8dd2420a6d0b36827742bba0bdd0bee8269c3b4e1e970acb822dc125e096f062f8337c2dbe4677302982b6417de08b30559878d41aa608d3067b831cc11161f533ff790edbd2430b71689085e9c172e0ab705b7b3703a2430b717f1082b24168e0b6705ebb3703fc4308016d60b508417aa1f2d531087a943b4a0c273b58822cc1aa6164b3272698861002b2210b80821843c8e17c7051382a9c2b4e0c670463820d53381b22185b88202411660ab30f598354c11a61ed3063987aac10560c6b04009087c2d921ec904748255ba8430b717c10ba0842f8e1ed70ae7b3703f0430b710553824dc10decdc0f410c2dc5a042c0210633826dc11decdc0e810c2dc42b4e1f370f37b37038043080105b8bdf042d921ec906a3bbf06101208b306a997eac12adf7c185b8b9f0410c2162766e079f0610029bc10f5282694184e76b117f0822cb3783ddc105139ef8c11660ab30f598354c11a61ed30f55820ac18d61f23234382c0c6309ddc185b8858d51b821e4766e0dca1c10118dc1ef60a6704a86ad5c185b888a5c118e0d7704049c4a43f6e51bb38659d63b3383080105b89ca1c52c20c610b308249c15b22297389482b1c3e0622250469823ccd659)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfe0905ea99cfc3faa08350b9687d24199276b13c2c822cc19661eb3056c91f941aa617530f6987aac12660b4b063585c8d2212b47105d764427df221f9306469c81cfdee094eff04fbe443f260b15044582a2c2d160d53046982b4c116617ab0ee5876ac52c27b76e304c2dc4154683e177c887e4de3e21ff1057c85be42bf20bc70fe38779c2fce09d70617858bc3c5e0d2f0b9787cbc15e209a30fe7829dc12f217b1056cad5442f8af5f169f8affc4dc8a09530b698354c3da61eab061585c8c3e46170377c8a3d441ada0d4304a18793c105e0b792e5d6ffc61002ef910fc98bf75f7e2d7f10b748840c74ba265cebf8fbe443f2609731e7287b4c3d162bf8fdf8fbe443f2625690b4587a2c15a61ed30ed5825cc7b5a1f22e9f8e3d44179e1e35114b9c4a42fee6be3046987f4c11e60b2b3f9a85b841742296cfaf8e3d4417aa1fd5041a9ffbc452e763505e78254ca6c20ba106a985fdc17a617730b709acb3e3e383e177c8a1bc43bbe0bdf0bd387e9c172e17970b5b82cbc2cbe1e5f066f82b7c2e3e96f10ee2825e5f46196f1ea988a585df221f932c1c61bc61546ef910fc9a3d4504a2c4f104ee8577417ba17dd0bd18269c3b4e1e970acb822dc125e16df233b82fbc15b21e35067b88a5cacee71290687939dc1aa608b314b09dbdb89e30aa351b8857f417460867053387e5c18ae15b7045787b7c175a086d77c887e4d26e237451e7287aac13561dab06a985d4c15a60953045982c2c2d1629617a188207c15b283e177c8a3d443dee6e450f1a88a5cffde0a95389485d943e1e1f591d2e64dc7df2209790f7b68dc616e20aa341f0bbe4508e2158d0ec682e34194e16a7044b82a5c1a6e0a2f042f8357c2be21e1f0bd8b65c412f21f76ecb8c2b65df221f9347a887ddd1ce2f4310556857bc13961dcb0f1a8354c11a6229704a985f2c2ce615ab37229c4a544a18e71f7c887e4d1ea217c52c29b05843faa0835390a85854452e7fef0af78254c16a647e5172b9c4a4422e0d530ba98206c18e61eab049982d2c3ed6172304ad877a4af5e1d8f4a3882a7d68e30b43275b827d328e30c8d390385d3c4c124a14c238ebec5df22bfb10be382f9d90e209790b3b721c7aa6217c514b0822cc15660d530469831cc3ea6082b3d71859db7f63f7b106338215d85a2f830d7d8c5dc4141216677bd8fbe442f62fbb10ee2825e4198e08c70473be0c3f763d5310fa482324118a1ec50be2b4ec4168e1f4705b3b0b43a7635a0761d885e443c8ec2d0e1d8e0f85bb620b27068bb0b43bb63080105b8bdcc585a20c610530859842b4e1601048082b65196208c76558b26c4158eef910fc99addcbf5e6b2ce4d8e3ac51ea21635114ba0f85df221f9335bb87aac13560d530ba987bcc10961633049a87b456d618eb1c7a8878d4bb61b6b1f7c887e4d1ea20927659885b642e726faf0b1a87b1c4c7226c131f29192b9563ef910fc9a3d44114a162505bc8571cd6ee6faf04d587b1c2ea61f73359682b1c2c6a53612325632c707c2ef910fc987c9c191a08c7626882de42b8e70693a6487aac13560d530ba9878cc17e617cb0b19877cc2e621ed16798b7cc411d216b904949c8c3be63ef9105b482ea4e9ca0a38e798ced24d33a16e8fb98c200416e21f9104288314414a20997056ca3d4411cebe510f0bb34c5da62cb31f7c887e4cd6ee1eab04d58354c2ea617cb0bd5877cc2cd6d251348a9b1ec7961ed31c7a8972ec2e2dcd31f7c887e4c16f24b1b0af3754c74aa2c93104308791c2f8e0aa70ad385e9d07c2ef910fc982b64e2ddc931ca18b84c43e8e15d7059bbe0c42d6de131c1f0b28c43f4e179705978797c15be171f41f0bbe4412461f9347a885bdceb5eef910fc98356419b2558f0b877e8c6a86a83e177c88248c3f268f513ad7728c62d46825149188238c174ef830c918fbe443f268c317a1885ec52da2163506ac87d642eb243ef3e07a00c318630cc76a187d0c7df221f9323a7750c62ceef830ca18c5a8c16c617630b3382f7df0630c010ad685ec500621dc905e485f243f921f67065b876dc19da09ed77c89462c1aad80318ad685a8db5a28bd106b187db42dda97d1206abbe4412468f5136ef65f4707c2ef91049187e4d1ea298d1060f87c942e1a64cf379b82f54d19d8bd18ad685a8ddf22b9d10fee820f4147a50d56ee885fbc2e1a5986eee8c565415eeef9147a8825e52da21e350bac87d644dc61f8f058782a445d8a172535506e747df221f9347a8bdb45c3a2f1d10f92b9543e3a383e177c887e4c2e1a73aef0e8e0f85df221f9304bcb7b442e1a716eef68fbe443f268f5106ac87c94d4f6b6d0fb68c2b658da1b6d1f7c8825e52da3ef910fc985c34f89dc6d1f7c88248c3f26170d756876b463b2eaad106737ab46186a9660d568fbe4412f283e177c887e4c15b2170d23a79a5bcc7ddc2d18fa48232419921dc50be28a58411660ab306a98234c18e61f530415a9344f5c60ce6d268e584571a1c4d1c7a89622cbb564f3adc68e2344f5c609f6cc68fbe443f268f5123bd8307b11a37ae32a1a8355dfea2ef910fc9a3d442e1a408706bb7fd47df2215950b86bbe443f268f510f1ab57031ea315ad77c887e4c2d4a081d05138305c3bae09cf0637825bc1ade176f067782bbd3aa21dc53df1822cc15661eb306a98234c3da61eab0415831ac2e1a5a86cea8c2b65df2209230fc985c348e9e723edaa8e0f85df221f933ef779546a40e0d76d2a8c200416e283e10bc887e4418a2094705b382f9c182e0c9704cb82e5c10ae0d17047382b6564a243b30f0baf9462c6a68ab11f388a5d74a217170646bbe4412465361172b9b32ce40e16250692948ac5211ba51a9b082b9ddf221f9335bb830a4135638c93cfb6c9462e1aef90e928fbe44140a0d03061c689463c1e1f592a92609462d46098d067182a9c192e0937059b830bc10de0c5f052f82d7c2ebe90510ee285f1452c208b305598354c11a60c73044587d4c1056ef910b8694c4c11ed9051856cbbe442e1aef91049187e4c8e9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef91478482a04159216c90f64827241a8e174706b385d9c2dae1ed70f1b824dc2e6e1f37055b87adc136e08372c5b8255dde120ad941f0bbe4412461f9347a8990bbde1317c514b08fd2411d18f098400a0f858c121ea504d287694184e1627040b8285c17ae1ecf0ae787ebc10de166f0f3782dbc3ede08ef0ad7879dddf2209230fc9a3d4412f2) (ReplayFast.packedGroup 0 0xef910b868200507c2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116)) (b8 : f 8 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b52 : f 52 = false) (b56 : f 56 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b80 : f 80 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 53, 65, 73, 97, 99, 104, 112, 136, 145, 153, 160, 168, 193, 200, 207, 233] := by
    by_contra hno
    have : (pos 8 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 104 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 233).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h53, h65, h73, h97, h99, h104, h112, h136, h145, h153, h160, h168, h193, h200, h207, h233]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b26 b32 b36 b48 b49 b52 b56 b68 b72 b76 b80 b84 b96 b100 b103 b116


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1f1c071d058e874701474123b008e0f0e838743438143b8087070743fda0fec07ed0df6c17d83bda0ded02f60cf6f04f600f687bb41dd80dda1aed82bb00bb439da0cec04edc31d811da00ed0fb607b681db61b6c0b6d01b6875b035b7c32d812da016d0f360736819b61a6c0a6d0136871b031b702360436801b43f581f5a07ad86eb02eb4075a1dac0dade0ffc05ad0cd6826b006b43d5b0756035686ab41558055b872b032b4095a18ac08ad802b07cb41e5a072c1b2df82cb00cb43a5a0d2c052d0c96c1258025a1e2d07160316e07fc1a2d0516808b070b4185b02160416800b43f981f9bc0f98379a0bcd01e60ee686ff60dcc05cd0ce682ff027370f66076681b3407f83bfb06fe02fe867f413f803fbe1efc0efd037e86bf02bf405fb0d66056680b343998199b813306334119a00cc1f4d07a6c0e98369a0b4d01a60ea6f06a602a6865341298029a0e4d819306934149a024c1cfdc1898089a084d00260fc6c1f180f1a1b8d05c601c6fe1d8c0d8d02c6866302634031b0f46067e83a340d18351b82a300a34391a0c8c048d0446c01183e1a0f0d03860d86f05860186874341a180a1a190d8243004343c1a0e0c060dc3418141a020d0e060606c0818101a04fd0c7e0006f87fd03fd40fea1bf40bf501fac3be81bea05f50cfa04fae01f41ef5077a81bd06bd415eb017a0e7a833d409e811ebc01e83eea0f7503ba0dba82dd603741d7506ba815d065d704ba047e805d401f83efb0f3a073a819d434e814ebf013a0e3a831d408e810ea007587ed03ed40f6a1bb40bb5c07683b6a0db502da0cda826d601b41eb5075a81ad06ad782ad00ad4396a0cb404b50c5ac1168016a1f35079a039ae1b340b350e9a83df01df60d3405350c9a824d004d7c3c681c6a06350d1a051a808d61c340c35021a820d07f5707ea03ea86f5417a807aa1dd583750175433aa09d401d5e1ed40ed5036a86df06b5415ab016a05be8735406f819ab81350635411aa1d7c00d587d503d541afa07541b55fe0b5403550eaa83550155432ab02be04aa805543ca81cab81950695414aa02541c55062ac08a810aa00550fca07caf0dca05ca80e543b2832fa0d95816506654132a01941e95c12f81d2a06950d4a054ac02f83cfa02950e4a073ef832501254012a1f140f15038ac3628162a0315033e0d3ee1d140d15053e814506454122b008a0f0a809f438f81c2bc18f808fa1a15050a010a821f61c140c15020a8205000570ff207f281f9437c817cb0ef206f28179433c813cbf003e0f7287ef41dc81f7a06e586b902b9405ca1ce40ce5c09c831ca08e5007207b281d961b640b6501b2875901ef783590159432ca096401650f32c1cc80cca1a6505320ddee02640bbd063281190219600641fa507d281e902e97c07483b4a0da502d20cd28269601a41ea5075281a906a9705520152872941948094a08a5802907c941e4a07241b25e0b2403250e92834901494324b04920092878941c480c4b868902894044a1c240c25810902094004a1fc40fc5fc0f88077a1dbd06de0de282f160dc405c50ce28271007170f62076281b143588158a02c5873103314098a18c408c5e05bc19bd04de806f003143e8b07a203a286d141688068b8751035140a8a19440945805107af43c8a0e440645f0d220522809141d78388a0c45811102114008a1f8406bdc1f080f0a1abd0dc205c280e161d840d8502c2866102617806107a141d0a06841a850542c0508390a0c8502420442e00841f05055e80af072f60f0407050d8282c100c17e1d040d050282864102414020b0f020302832f43408140b808107014180a040408050002c3ff01ff207f90dfc05fcf01fc0efc837e433f003f21ef983be01be435f20af802f9c39f0097a0cf90c5e045ec09f031f208f9007c0fbcf802f03de40ef21b780b7901bcc3af01af2197904bc00bce1e780e79033c869e029e438f3063c023c821e400f03f73c1f700f721bb905dc01dc876e60db81f3d079e81cf06cf70cdc04dc82cf43d701d73019e0e9e872e431700173fe1f380f39039c86ce02ce43a73069c029c864e412703c73834f038e40c72053c1a39051cc0470187204390fec07ecf03ec0dec864f417b007b2093d8776037640bb219d809d9c0db035b20ad9016c0e6c8336604d818d9006c87d603d67c0eb036b20b5901ac0eac835660558195904ac805607967072c032c8696414b004b21c5983160116410b21f980f99e07981b9905cc80e6076641b3302cc0ccc8266403303d3383a601a6435320a980299872603264093208980099f87c603c640e321b180b19018cc3a301a3205190c8c048ce013c01190f0c8386018643c7b0d0c071e8286404303833c0c7818321a3d020c040c800661fe807e90df482fa028f7011e01f4877a41bd00bd30cf404f4807a43dd01dd3e06e81ae9057480ba073a419d302740c74870f411d001d387da03da4187a07681b6905b4c06d03ad20d6902b40cb4f04b4021e805a43cd00cd21a69829a009a438d20c680469c10d000d21fa907d403d4c3750175203a90ed406d4fe083c05a90cd4826a000f43fbb0f54075481aa43550155383f700aa40fba1ca80ca90254c115001521f290dee0d94f0e940294864a4125002521e29838a018a434520a280229c38501852042904140014c3f901f9207c90de405e4f80f2077241b9205c819c904e4c03903d920ec905ee0364e03dc1ac9056480b207324199302640c648232401903bbbc3e901e9207490da405a480d261d480d4902a486520252700a40f24839240c903493052406ee8092438901893f02240424801240bb81f12078986e202e2407121d880d89c0b103312098900c40cee87a2609dc0e8900ee81a206a2782a200a2439120c8804890444c01103e120f0903840d84e0b0803090e84834201426190809090084878203827c0c1034120a0901040e048302604080809000487fc03fc703f80df880fc43be01be205f187b7067c413e201f01ef1e0ef006f10d7882bc00bc439e306780278863c401e03ee383dc01dc436e20b700371875c035c41dba05701971fe097006710d38829c009c438e302380438801c43f601f6381ec06ec4176206dc03b10ed8c1b60136201b10f580d6ef056e075881ac43560156202dd872c0737419ba0cb004ddc0960316208b10c6e0f98c1e6011ba07310d980598f80cc003743eba06301a3107aec04603862075d06180218e083000310fe883f401f4437a305e801e88174433a013a3c03a03da21b5d0768036886b460ad002d10e6883340134704680fa883d440ea036a305a805ae80d443aa01aa3f02a80ca88254402a03ca20e5181940694406ba1d5c0a51c1ab818a204510428002887e460f9007910dc882e400e478764036440b22199001910f48c1d200aba06910cae04aee015c0a9106488124002461f100f11038886c402c47c06203a220d1102880c888244601101e1107088797018470d080508808443820182204118204000443fc20fe007e1e1be00be10ef083780178433c304f000f0839743dc01dc381b806b8415c202e01ce183380138431c208e0065dfc34b801c21f6107b003b0829761b600b6101b087580358702b00cb08258402c03cc20e6181980698414c202601c61e04600861003087e803e840f43012e0dd082e8407403b438368071740b4219a009a1806807a841d420c5c1aa1f0550022e80a8439401942085d8017002841e421b200321c3a403f3a0d2102900c908248601201e21071081880688782880088438420f9c0c210210c104000421fc107e003e0e1bc00bc101e0877001e761b9c05c10ce0827000707e1ec00ec1036082b000b04398306600260863041180018387d003d040e821b400b4101a0c3a801a8205410ca004a0f00a00f20839040c8034820a41809007104188204400841c00803f020f8103c005c0c07003b020d8102c00cc0f82e70260403021e800e810340c3500150202810e400640e0480088101ce802007c041e0303800d8082c043b380603c3a001a020d9d02800c808240601001e01070081800167705000cce808041338380300ce06008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa33044587b2c14e2091517e8826b43d5a08a11e488279416660c530f854ad2611160a8b0b4587e4c2ca6095305d58572c2b5609ad0f5682f0c3c9a30109b24c786c3f212649867582fea749308f10b1185af42cc6084506928341411321f090ac88556260932df10f434812610021f710b38829c419a20ad110c44ae26109a084899c4c21a42b0123898516825f448a12d89848487a8c140a09850ae24a626180a090898c4ce7c418e521898ac0824c412112e898b4d8266c3ed616eb0eed8336c4241228991048598a79131dd9041c4b2263c9a08e29a44c58e43c721d790eec4a22660c21f089844c20042f923f09840082f242dd215d69384c23c43ef208310692875c47a131e051ab04b4262cc6091d1a988551a72131f470f3a833ac3df521098b75826ea7c1308350eaa4b82619d61ebb0692498262dd6167a9d04c5d3410912a09840c8796264131f850f84488263e121d4704f58566a681316bd0b31490262ee20b7105e88d58260131d6b047582dac19d60b1b0f4d8ee4277e315b912f882c6a67e31d830f5148fc616d61d6b0ea04b7c616d615da9af8c7dac167525f185b5834ea73e31f9306994a7c618020c210510878e27de30a2305ee87f743d2a0a5e9d78c75ac16d639209978c300411e20b710bb8876c42f621f090ae88750261e308190b2c483c63e9a1f089fb8c2eac3d452f718fd58da426ee316d10ac449dc6105a0ad49db8c2dac2c0d2b718b31879f419f923718fc982eac6d212d7185a4826143d452571847887d241a492971847887e241a492171862985d4a7ce31793052987e4c2ca60a0b0fd58b6c264e31ebd054c489c6180215590f508796268e31ea90bde825942c4128718ae287e4c141520718ac087e4c2f252fb18f518f9843d9527b18639859cc3f26165305d58782c5b6336910ae24d6c6180216230f498564c2cc61e470aa38751c16d60ceb04f582c6c11d6159b1a284f2c619d61f1a9658c205c3fee0a0f05fb8775c616315ad0413857dc121e1e0f05878ecc63dba16dd13f08247246630cf91e98c7de41a5d2d3194988777a6a630ceb0483494c63c6e0cc30adb4a4c611e216230bc6832bc157e0cc30fd882dc417ea0b1b05b5877ea786331c10b034b0c614f20c850ae2490c67a4236009c18c594c15e5283185d483214167120318b5e82c143d312fd18f5682f3457a127d18b7d8ef463ed6171a95e8c26b456221eac91e8c5aa43c713dd18f42829625ba309b3062985eaa4ba30c010bb882dc42ba20bb10ea04fb463ed60b9a9768c3004108e164705b5827ac3ad60a9b064d8d14259a3201118884d3463a861f129268c2a6c662228d185b585ec4724120d18fb5828ea7ea31f71051187fe4100a32109da8c34a42e312b5186418578a66a31ff90ae248d4618a617729ea8c7fa416312d518fb88288c2df21ef90ae24a546100a1d4c98a8c2ca411d921518b238f2846b412e518ad68588c117a0abd048e8598c105a3d909e28c24a43dd12c518fa68578a68a3201114884914616861f129c28c782c2b8928518fb88288c3c9217cd053887a8c7cc20a329dc8c804451412b918fb88a6441445239185b5825ea7b230ac3053e87c4a6b230c0504714964610020ca5049a4a646149a164d1908486463ed60b9b04244ba4618220c509b48c288c19260a930f514aa4614460c6d053687a8a79231f710b38829c42d121e4904844a2463ee20a2305e6877345e2309090aa687a8a4e231edd0b6e8247256231dcd1b084cc4618020a9b0f4d82dac19d60b1b04758a4462ee231118fe88750242230b6b054d4f8462b9a09cd1b08c7dc41446094d0f268c84612121ea304598754c18d5341185f087c2248231f931c08c222c3c2928118ab18c0462fc61ea29008c23c416e2177104d8888824fc30c0104788581c120e0b0705b5833ac13d60b1b0f4d87bac16e2177105e887f446dc31f0904d88750275c308210ea04ab8612c61f3c9970c7dc41446088b054587e4c2ca60d3305d58572c66c209ad0f568dd862c9a0a4d1db0c24242f9a1ea299b0c7dc43d9209c904844b5863b9a1ea29ab0c76c43e1125618626826b43d2a2dc104e5485863d463e618fc982eaa5cc31623048982c4c17e93a618b458a98612a615aa9930c792c18a609ca9e30c322c18a61e4a9a30c300411e217d10ee88ec8260c30ceb0f4d48186180208f10f238551c3a8e0b6b0675827ac163608eb0acd89a826b430c0104788211c2c8e0b6b04f5875ac15360c9b1350c2dc42ee21d410ed88a48245430b6b0f234f28613d617b113404d28646421d409250c57147143168504844a286180208f105b885dc43b620bd10fe88ec863e121d410f4d88c8619d608ea9e90c791c7c420b6b0ed88e48616360b709490c57443e1131218fa1824724243081904ac4f88611e21e470ea382dac13d60b1b0acd8f08244430bd10f844f0863e120bd10bb84d0861446154b05d5823d4604309cd0f514808618a61e4b0ada4bf061802092d0b5085ec4136215a111e0c78b42ba93dc18fc987b2a5b830c530bc54d7066c0225c18f238e504538321c118e0c2dac163521c18600823c43c8e1d4705b5827ac1036159b0428831442d4220409a60c3004170e278104f585a8441831e1b04284fd06180208f10f438561c170e0b6b0675827ac3ad60a9b0f8d8786c788139418600823c43c8e15470ea382dac19d609eb040d82c6c11d6159b1e20c214418a21d4105e082f8412e217490f8448106112209710ec487c226f0315cd048449e0611e21e870ac382e1c16d60ceb04f582a6c3e361e1b04b88214418a21d89044887c226d0315b10f8449a0619360b709d40c25c455031dd10f844ca06157a16629140c214418a20c910bf087502490308f1050d87a6c10a20c510b48820443e1137018fac83214175217989580c20043ee208ef064f854fc62013501840087dc43d3e173f1880c560412120a531700c594c2e6536018b118264c3b2616629500c27ac3dd532018fb88288c2f260a530fc98594c3be6173305028348c1211) (ReplayFast.packedGroup 6 0x37151f8ac2dac10360c509b8ac23c415363681105c4ac5647320c50998ac2444173215c50bfc820d4473208509c8ac56642cd20d390ae285fe42afa3a29180a4985610020ca10bd4821a43e9e0aaf056c87614162a1da512f28297a602b175b0aed8a8227fcb0c0105128d8043c8e154705b5833ac187608eb0f1c85f443a8125e5847885c543baa09910abe8cc6470b22e890fdc830446d012ae5840087dc41446322505f4877a41a521da9123287e4c14161ecb0b55886e4178617c304768200c2f961fcb04158314c2ca61d5304d985ccc3f5615530f51856043fc617e30f9082c842b8a16ad05a48262412112465840083004144617930aa58332c179615811dec823b43c420ca10f9085ea410d216fd0f7e827f415ce0ad705bb87bbc2b7e17230bdf886e4159e09af0b7a826ac2b560ad90ec28594c12a615cb0b458e49412be17150eea855f413221d591c2c8776c3fc21f6b0bb587502724b1f710626826b42d5a340505ea833c43f99262584da82ed42c9a1ed09912c31cc3ce61f9304a982f2c2b5621b904764a09618060b291012c5f0c4ef20be897e2c20143d4537c59462820024f8b082b0ac08754c2aa533c59d2287e4c2f260d331024878cc126609530ea9879cc3b5626449762c7dc414461e8d04c68bd14197d32c58639879cc3f2609530bc9834cc3c6620489462c2fa43bd20d291fa2c29a42b012f45912285ab42b9616530b39826ac4c8923458f2e82c527a8b1d6f05778b54414161e0b14a2c7e4c2ca60bcb0b39826ac11da26459922877a2748b16ab19748c91612ba0bc29122c7dc414461e8d04c6828fc167e28458b56823b470321eca9fc2ce6143f260a330b55886e411da1fcb04158594c3aa617330aa988122730b1793069982f2c409208ed0499886e43aa61daa9d42c8ae42b592a859ad485ab2650b08010494834a43c7215810bfe8a212710b15811442cd4a42f853085840082db411ce084f10dc834a440e216aa9582cf704660b0a2305d5825ac14261ea29a82c23c4125a165504aa85e24199921058b298294a7c0b08010f9283294175e161f1a104a816139a2a909902c2c0c187122058abe82562780b09cd0b564b0162f0a16629a02c5aac3d561f9306298212c2fa61e4b1edc87b443b6927f98abe8556277f315ad0b11857f417fa0c389efcc30043d0e098705b587dac3ad616db1d9c875027df30aa904cc4bbe6119a08489b7cc57ec13d6093a9d7cc5b6c55f31f6b193c4cbe62b5a16230f3e859f45a1134f99bbc8776249f309ab0be14e3e63ee20a230f0487bc41646397897bcc31842b01377985c287c224ef32a610f394ede63f220b8704f58786a46f30991060c4f5e6180215ad055287a9412a9397996a88582c12160c530ea987d2c3b9626798ea6826b274f308f105848d1e264f30c1b0628489e62c6a0a110aaa4b1e614221e989a3cc300411e21761047085c242dce1e991b0088a8415b527b98ad882ee277730b4d06418e42456a123b985a68ad427b730a2304fe824d26b7309ad0f568dca45f521f931164486e6144616fd0f7e8770a6d73164d05268d6a27573164d1bc04aae62d1609530f1948ae6123a1607048382dac19d61e870aa38d80419f920b98fed834ec3f7208790ebc85762767308a90f0882662667308010fb8823b4179617cb0fe5820ac3f260c530b298754c14660d0b044587c2c2e6615530b38829c4409226590fea85f5460320b1504508560413ca08d106988242277b31f1f04cf823b267b315ad0f438261c16d61f6b0fed8581c1476091d065482a0c69112ed98fea8a3645732088b054585a2c3f26165304a9834cc2b961e33152c4a3662f260a530fc98594c2e6626589bacc7af42afa0cfc9dacc56b42cbe17ef0aaf82474146a157d065e833f272b30a110f5e8266262b30a110f5e8c8627cb308f1054d8c82464b12659851987b2c54b320e904d64c96618021d6b0bad8576c3a82081911384e1662afa09910fc88206c16d62f998bad8576c103215589dccc7a443e112b99840087f5462512399840d8586c16d616eb0f23826ec5c3129998600856b412f61607048e85a943d4a0a350b6a4aa66100215810b7285c54162a1fd50b32492662b5a15dd048e8c26676e21706904cc28d41322157d067e8c1243ab13b198bad8576c61e13319859d85cec3ed60ceb0fad82f6c61e13919860c85a6252331f090b3182d0c145a1f12970ccd8041a4936198ead834ec16d21fb8950cc2dac1035321984cc87e442db62c198fb58306a68331ecb13d48e0663f260bca940cc75342d5930198400827042cc93fe98bea87d942e2937e98b3282c524fd308010f60827042bd223e9858a8f7a612e61d530f454d7a63bd21f9306394e7a62c461e4706638d8042cc61e7d041685e143e253ae98b118d80456e132e98400828cc3b660c730b38877a42bd21ec11874c23643e5120e99e4887ab27ed316ab1c34826aa6ed31f0905c282ee276d30a230626826b43d9615cb0fc98594c175609ab14b4c2f0c2f86216984c18f9a610061ea29734c2dc44ba236809334c7b343dca08f49534cd3047e813269850d8f2c42ee13c698aea825ec68d30b6b1234c206c10a138698fc98594c2b9609ad0f568bea6129a1e4d1ad449ea610021ecb0ae587e4c2ca6179305458e4a26b531f710511834cc17563b6098d4c7dac2ed521a98ed287c527d530ce50b8a4baa614460bcb0fe587e4c2ca61ecb0fd5882a279530a23044582a2c49531f930b2982eac2b9620a984d687ab45e531e4d18104dca6135a3e110f564eca656920a229594c20042dca1e5d0ac08b4a6178635298bc987e4c2d5539299b14823b4625317150f8a85b945c5317a50ac04d8a6174a1f149314c581c74530b6b1514c2aec1a493229867282e0c2e2a3a6105e14d0a610020c4d0ed289584135a08a5064a87b2c6f931f9304c549f262b5a162305ce82b8c2d0523c98f238f72616d60b1b0eb84d7263ee20a2305e587f2c3f2616530f6585ccc3f5626c984d687ab4129a1e4d1db048b261002)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f51143882eaa704716ab04d587e4c2ca635a90f058cd426f871f710f658772c3f261d5306998242c5b87335104844d70e3ee20a2306788e90c62861f930fd9823cc175635a90f5185ab4139615cb0ee58314c2ca61d530be98792c2c66167304d58242c2b6a0be90ef482f0c2b8a1ed105f18760c2c320a710b348292418b1314385e98592c3d9615b50b568a1443da13a438fb88288c3a92098517d885ab258870a23042685934189a0bef17c187a8c55060baa97c1c7dc414461de3108182f0c3fc60be30ec185cbc3af2318304848aa0c1a65318386248ba0c47d21de89741c9a0c47d20be89341c24a479062a838fc98222c162922839de8828ea79071fb30479859a47e0615c50f058594c15160b149f81c5fe42c320c59048887b642c6a1623192a8d6544b820b6b0b3182d1c157a15e29881c5f0c420715ab04a985a2c16293603840087dc414462dbd16a682fa43bd2314d0494834a43b52155d04ae831a42cba1fa905348798412c21d610f638771c3e4e16a705338559c19ce16f10ef882c9c124e0bc30b13875e42d561eab04d5856ac3b560ad90ec287e4c18a6165304a98754c3fa61ff305d5825ac2ee61e2b0f058572c2d160933163e899f43c462e7d062685cf457ba0b18973ec5ab4139a227c933ec288c3d46158504028571244fb1eb105388d01258fb0a230bfe8200c3d463dbd0b56826b418261dd50ae285fe42afa301505b58d65454513dbd865a82c525b7b08010fb88288c644a08ed0ef482f2c2f961fcb0fc98314c2ca60a330b55821cc19e61fab05e185f0c459a08030b5a87a8c2ce21fe305f18760c55ca15610eb082c0418b21668969ec2db42eda08e7046b829b47f0a2ae4909ecc0744c7a08e7046b8bbb24c7b08010fb88f7742ca215510f008a1743d5615ab06298254c17661e4b0f3982fa470ba0bb5054e87ca257bb17150b22834b414253ddd840087dc41446205d054085804160216f1142e85aac3d5609ab0ad5876ac3f260c530b298254c3aa61fb3042582f2c175617d305d982fcc3c961e0b0ae5879cc12660be90ef48e1746cba0a4d0f5189174140a15c50f4282a142cd1365d8b568917411da0a9d0bda826d43da2093505ba829c248bb1dad0f944e17618061f28942ec5f0c18063bac902ecf1b4473a1f93063985aac3bd20bc304ae88f32473b0a230bc9834cc10960bcb05d58a4745d3a17c31c0e8f9a25d3b08010f55826ac2b560c530b298254c3c9615cb0f3985a2c2d5a0be90ef48ac742b020a690650823b4153a0b14958ec200414461ec10ae0856d42f6a093504018c082523b1f71051185934149a09090f5182614703a1eab04d58314c2ca60bf30f05828142b89381d85e18260c4799301d8511855dc61120c730539859cc3ce61f9306298594c12a60bab05f98782c2b9615ab05e185f0c10063f2c9776c200478da332d05368b53417d21de904ae829a42cba0bc30b5587aac13561f9306298594c2f260d33042582eac3c9615cb0ac087b042b822e6d0b56856d42f6a093504018a8125cdb1f710b26829346d72090915488261466093c6d840085a7c1a021fad1dd687aac2b560c5304a982ecc3ce61f2905f44eeb614460bc30be18200c555a1f2905f4831cc14e616730fc98314c2ca60bab05f98782c2b963f2c9556c288c3b660bb30bd987e4c18a6165305d58582c139617f31f96c7a8c3fc617e30ae285ab42c9a0a049996c2004785a23cd0b55856ac3f2609530bc982f2c3ce6168b047682fa43bd23a2d854e85ca4645b0b151116c32842b013c2d851185bf413fa17ad10dc8c8943d560be9062982ecc3c961f29040087b042b820bb491e6c7dc4144617c311668300c1006164d047682f2c3f961f930b29877cc141617330fd58b622459b0a2305e185f0c18060803047682f2c3f961f930b2987b2c3f5630110b564ed361432344d0636829b4629a2d4d8f398b93412a608030ad585f0a629b1de91be2825745a512e4d8511831cc3ce61f9304a982eac2b561ea304c182f0a689b0a231572825b43bba0bdd0bee87f74107a1d670eab829dc2ede1f1f0f1f85afc137e0c2f0fbc8d7543f261793069987acc11e616f304f985c2c13b21ed91c468775469192c8d847285c52691b163513868297a711b25c11b008fc32611b1fe10448875027e1b3b0d052f87f544e1b1da512b04ec3642ea08850ee28bbd4521a17a9043487d3c3b0a0aae9486c20043ee21581069482194756a0be90484829cc2ce61e7304b98312418a6165304a98754c2ee615cb0ad587a2c1a320bc3058a87c5419c217d504f285dd43eea16ad05a48213412221f91150c8c9525deb08010fb8877a43f3216730f39825cc3e9e165304a98754c3b0a1e0b0ae5856ac3d160aaf0ae282f0c16721ff90fc18242416621e490ac087ab410ca29758bea8279416292175860087dc411e21623161a85fe43c0a09050b318b2d416d6081b1ada8242418921f090f4d833ac11d60c51042887f8412221d41064887d3c2d0a0c589adac2004756a1581195a877a414e60c530bb982c6419c20c509d5ac34a415c223d4995ac5ea43e9e099104284b2d610020c010fb8823c43ad60a9b066387c24189209090b268c4d417d21de90694856043c4217a90ea087d3c3fc23858989ac59cc3ce6165304a98572c2b5616ad05e185b343d063c358f3e87c4a586b0c0104788ac5447320d25060887f8415760b6b0eb582a6c3a821f0904488214247ab0be9068c88d4414e535d58400831cc16e60a0b044587b2c2d560be90ef482f0c2f8609290694876a43d0617fd130a8560410a60a5306298594c10e60cf30b9987dc43db22995052f858d46b2a21950442877142b8a1ff904848312460aa09110aa485ab4109a3469192ac23c415361f090428877441822385584248fb44183530558478831643e9e157d04c88ba243e121dd10608878e43f222c19051d4d6566c023fe514e08791a532b0c4d0fea826b2432b1f711c8a87d3c17520aaf198a831642c8a1685058c8242419c208890f44826b43baa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d191dc56ac1785223b840085704162a155d047682f2c2f961f93062985cac2d561f0b0be182f0c13ca1e030bba8eeca7bb70a23057e82b9c15ae1eef0f9f856fc2f5a0a6d0b91831fc12be322510dc8b74c3db20be90ef485aac3d5615ab049487e4c18a609530bc9855cc11e60d2b058585a2c18fa395b0f1787de46b82215a9cadc200414020ca11bf44856e100215811842834a42fd21e2f0b028b0d462b2088504888264418b20ace9c2dc2afc50b71def04f38275c177e0a7f1ae04de6e3bde09e704eb82afc177e0a7f051a8d7025b372995062687694404209ca94cdc31cc11162c6a90cdc7ce4162d3e9b85118258c2c05369b84238291c75370b6b0675875ac15360a1b13794b26e179a09e49a4dca65464c23aaa9c4dc20042f8632250ef4856ac194209530b4585c5276370c7d052c4ac6e2eca1ecd047a48c6e1a220a589e8dc2b143a8a1f451b4889ec417561fab0fc98594c11161fcb16354986e65c2321b150dc21943e29321b840089d2c77d6158117f587e4c179617150f8a85b943f4a08ec97f5c31cc1a161ecb10e54efae2f260a530fc98594c3d962deb8fd58d7ae135a29cb0f564e7ae6dd63ea913a589dac11da1fa50f8a4dbae59d60d330b9987e4c2ca6088b0fe58bdaa59d7276b17b58222c15161f930b29883ae175615cb16b54bdae7d52376b974587c524ed70bcb0fe587e4c2ca61ecb1eb5c7eac5ad709ad0f5687dc4144609cd0ae68bc4242d71f710f44826242e31366b8bc98554c3f261d5306398222c10562c6b9005877a42e2a386b8aae823b250d71f710aa482c4240d708010f658572c3f2616530bc9859cc15161f15165582fa42b82158092d5cf8ac68323f0a94d5c2b942b9a17310f7a82d2415420d3904a14eaae3b4a23f29555c33c4162132ab8ad6821743ac93cab8aba856d2595708010b3982a2c3bd20ca10b8a4c2ae156a16649055c5d6c2db639189795c20041a6617330fc98594c18e6088b0529877a46a57222d0b8a494ae100209790f8a8570417d1212b86428c3ca7c5735cb13d48a8ac1a663c2b13a54a8ae4796382b05d58f0ae2f4a1f93044587c5248572b991ef94e0ae100223cb05d587eac3f26165306398342c11160a5310e58560247971f7105118da444d9135cb8fe58d7247397165317b84a72e3ee2376105114872e10021f71051187c542e2a16e50650877a413d20ac5054e87ab4135a08ed0fe58d7242ca616650fd58dd826e9717cd048449d2e10020d330b9987e4c2ca60c7304458294c3f9615810f8a85c542dca0ca112854b92e1002368b1f858be2c58962b8b06998e12c2e652c4b840082eac3f56384b8fc98594c11160a531646856025f172d8b15c582eac4b161faa95c5cda44135a3691144887ab25b170d330b998962e3f261653044587f2c3e2a3fe91745c319411d9368b840087b2c2b961f930b2985e4c17960a8b0f8a85c547fd208e51845c23b418ca15809f85c7dc414461e8d04c682ab276170801056085b0417d23de90f8a4b42e2b1209089a85c2dac10b5250b847682a7413d1290b869482462621716930ae28782c2ca6167304d589fcc17d12a0b840085c543e2a0ca104328560268170801065087c84162a2ab905384802e18e6088b05f482a743e2927f39ea28efce193a17c295f9c327417d133f3864d875c247e70c4d04da4f7ce6c5208ec96f9c77a47bd2171492f9c580c2f6939f38600823c418a20851054887a4468221d409379c300411e22e91062882144611a1f089679c21dc2aee27b118444e3ce3f2609f29479c5734169130f385d487e6241e721110f844fdce10021f7104b08758416313b7385118582c3d56237395d1857127ae70bab0fd587e4c2ca60c730fe58c4cc3bd20be90b1387ea462a12673859482fa274e708010fb88288c12c21d610b138aacc3bd20be90fd482ca411da0bcb0fc982dcc2d563f329dd9c288c2ac61ffd142248ece14460c730f3987e4c12a60bcb05d5856ac3d4617c305e187ff44d670b8304764eace3c0617c29559c288c18e60a730f3987e4c18a6095305d585dcc2b561ea31f99c2c6412c617c29b99c2fa416523d329d99c5ab4178616cd0f4187c4a7a67080105f4877a41a521fa90bd48a0ca62670a530b3987f2c17d20b2917e9498ce2b5a0cfd0f4e85ef26467080105f4877a41a520b290634821a4506727c504764c0ce12fa1e589019c2dac1636177097e9cdf1411d937d38eb5825ec77a71d41054887b5267a7165b061d826a43c712dd384008288c427a0a1914128b4f47ca60bc90fe48571c120230890639829cc2ce61e730fc98314c2ca6095305d585b4c2ee61e2b0f058572c2b560bc30be18200c3d461fe30bf1857142d5a1ff9062685cf42bc20d189f29c20043ee22f630f40829443fe209c70ef38225c3d2e0a570aab8335c3c0217010578857c441c62213104987e4c179608ed16a6877a4122e1da904ae831a43f520bc3058b8585c13561d79056c876142ca61e0b0ae285fe42afa301505b5828d4157635c106924824e14460c7305058222c2d561de90ae282f0c2f86080504ae823b4459a17cb0fe5832d418a616530f8587eac3d4615830bf18a5d43d59221385118591447c61f93063985aac3bd20bc30be1825743fc6080313f1c23b43d461fcb0b2987eaa47c70a230ab987fcc179608ed16a6877a412ba0c690fd482f0c3fd215850f558788c18260c530b5685b4c2ee61e2b062685cf42bc20b189071c7b2c528a15ca97b1c200414463603059285c943e4a0ca5055387a9c132e08b70fd78787c2e3e1e9f0680822042cda31030bfe8200c2b9e2c431ae18988c110a164519d185ab43d9615cb0fc98594c175609ab0f518ae8e3fc60bc299d1c7dc414460c130f5182eac2f560c6b0fc98314c3aa60c7305b98592c3d9616ab0439822cc17d21de90ada826b4178609090494876a41a721f510644877543d0608890b97859a46e2a1d790ecc82dac16320c3b0f43878f43c721ed912e08241475d1262385118df0c2d5a382305e185f8c3d46) (ReplayFast.packedGroup 6 0xb1506988279277df15ad0b11877f417fa16cf0ad7826443b0a20990bbc876e43d7a33189f77c56b45ddf1edd048e4dbbe3b0a38589377c34dc176e0c770ebb88bbe2b5a3cef8b6e87b74123a24ef8b038241c160e0b6b0675827ac10361e9b13b7c7bac73e53b6f84008288c5b5e17c90abb824043e02086d0f368fc243eee0c730539859cc3ce6097316e987e4c18a6165304a98754c2e160bab05858572c2b561e8b0b3285f0c17860b1504f28560c2eea1ea30ab185ab25b5f3ddb1d7d8757c3bde09e704eb82afc177e0a7f0f6c8a75c549e382f1e578d7a46e5d3caf8ed485ea410d21ecf0ed7855f413221d851f97c75645e5f34690aed4dcbe2b5a0a2305e5828ac175608ed062e829a42dca1de90b398594c2b9616ad069787de470b625c11534892643d3a0cfd1d7487ef43cc630110eae4e0be10022f4f0ac08e93c17d20c730b3987e4c2ca609d3047982f2c175615cb047685ab418ba286b18678f4c42b5a0a231c2d8970454d224990f4e833f475d21fbd0abe8798c3d9e3dd10f514c33e3b521fa906348a53a5e9f17930aa987e4c3aa60c730415877a411da1da90fd4831a418ba294f8f67876bc16f21d851c2d88264117a24989d27c24a45a1d2a4f8696895dc1252260f1ec78cce45a1e08010ac085e4c3f260a3306398342c111616710ef48557461560b149ec7c20045a1e15810bc98214c14a615530fc98314c2ca61d5306398342c111615d30419826cc3a9617330fd5820ac3bd208ed0aae87ea418d2095d058a85c442cca39270f9a823d42d612d0f860082d041a520a4f06978581472b23159056d82a4447e1260f84008280477ee1f930bc982f2c11da0a690ef4829cc12e60c530ea982c2c3d162a9905268abda77ef080106398342c11161de9053487c841642395b047685f2c3f960c530b29826cc2e661fab1c934abde3ee20a230bc9834cc11e609f305e582eac11da1ea305348778c3bd20a7304b98314c3aa60b0b0f458aa642c9a23b70484495de10021f7105118cadc14020be90639829cc12e61f9306298754c2f260d330479827cc17960bab058587a2c11da2a99053485934149a09090f518778c476f0985135b8c6dc16f21daf062182cc4197131b78ad68e16c54d230d70f4e833f24d6f1fbd0abe88c6c3d9d32b7840087dc414460be90639829cc2ce609730fc98314c2ca61d530bc9834cc2ae60bcb05d585d4c2ee61f4b0f158782c3d16158104768c0dc3ec6154d05b185714121208850b4287fa41a5e290b0fbc8293c70b61605161a4c0de3ee2173d1eeb821943a9a098910b585714149e08851a8b4f75e162a33570f2e829745cda1d4c94ebc288c3b5a0d1d1d1382fa418e609730fc98754c17561e8b12338de5c5aae1ea30ef18f4c461af162312e08e16c2cc60abd1534833f42cfa249899abc7dc42d121e890ee04b55e3cc63c57049482ca4149e0d2f0f5e8581472b20adb0b6d82dac3ed61e4704c38eba278af080105f4831cc14e61f93062985e4c1856158106328991a6f2f08010fb88df9c622e1f930bc9834cc2e1615810b948319417d20b150539859cc13ca0c530b2985dcc18561e0b0ae585ab42b9a0909060285714110a2317058e834bc3ef2385b161a85814149e0ae10b8c48c5e2d3a153d05278d45e14220d2f0fbc85814562931178400831cc3d960a6b05f485ab4193a0a9d059485ca43e3a0b150ac08d64411c6085319008314c2b9a1f0b04f24df9e10020a23157387e4c18e61ecb05f485ab4153a1729058a8560410a60a5306298594c3e161fab18108279255cf0801051185e4c175615810f5185ca418ca0be91d3382c5241cf0a230fd282c5466ce0be906398e99c42c133678400832742e5215810bc98214c3f260c530b2587b2c3e1609b50b56855d413c93a678639859cc3f2616530b858572c780a09e49233c200414463bfb0ef4831cc14e616730f3987e4c18a6165304a987d4c13a61fd3069987acc2ae608f304f98212c2a960ccb065582eac2ee61e4b0fa5830ac2cd61e0b0ae5878cc744e36270fd282c5411420ae50b9089644724e16ad04da8280c1a5e1ea30fbc8e16c658d39278fb88288c1a5a164d05268b5c41211362784ef878d45f8d3a27849482ca4149e0d2f0b028e564684f0adb0b6d8e09e16d61f6b0eb582a6c183626f297e3cf4c44f8d37c7857282c524f8f08010fb88288c648e0b15045082b942e4225c11c2d8bd1c2d5a32c70f5187f343a9215c50eb185d8c2d3932c7851185f8c10260c130ae282964197217f90f67876bc3b0a2c3497a3c7dc414461623132387a8c3a9a1de304c487a242cc615c5044287a14586a1fe90582824143c32088e9323c288c2ac60b630b4e4c91e3ee20a230ad285f94113a171d18838ea1c1a5a08f511c387d8c2a9a15c50484825242c920aa091c3c7dc414461ea30ea6833c4131216890ae2859c4150a1e85055887c4415413a878fb88288c2c4616ad1283824246b221ea31a108778c18260c3f0ae285fe43ff20a4f06978970410621f0d0f5e8e16c777216629283c7dc42a921e4905504c41e3ee20a231103834b42fc61ea30f218a81e11c615cd14c44881e144616ad18038788c3c8609430f98833d2600f1f71051187a8c3a9a1fe304c48571277f71da90bd4821a43d9e1daf0abe826443b0a1d590aed8776c16d61f6b040d85dac2d3626f29d7dc20045ba6307b117dce1ec76f60be90ef4832742e5217c30b55856ac3f2609530bc985a2c64593b7b8fb88288c18e60a730b39879cc3f260c530b298254c17561f4b0f058572c2b5617c305e187ff43d4617e30ff185ab42b8a09890ea64e1ee153a089d10124c1ee41c624bb0ef48eaec47760a691cad823b470320d0a91ddc20047c7615810bc98554c3f261d53068585aac1056166505e188d1411d93abb844585a2c3f26095305e5856ac648a08ec925dc7dc414460c730b39879cc644a1f930b298254c5c9a0ccb0f05856ac3c4617c311d9894ee3ac615630ae285ab442771d490fe64f8ee44760be90f398c89412a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b0fd582c543d460ca105268cd9a9a230801196282fa44a3e17290ac08c47c2f26336715415c4462c4608ed05e585f2c3f963427067c87e4c18a6165312e0876cc18e60a0b04458592c3d9609b3040587c2c2e661fab05f4824a4c8227ce1220859046f022162ea208c28648341781184008288c2c461f8f0f94828442c0a0a010f608570413320b150ede827942cc61de30f5182934795616aca5f0c56b415be369b3af08c1ec10fe0cf906469fb84a3c175e18b119a78410fe0cf912e09f38493c169e1917d8200293c315ad0646947862eba0c230b81858bafdc316230f1293382ddc364e10f1294b842b5a1623127789704123a0d1d183d9f38410fd52e18b1189704d9c27ce18ac987a4c2cc56ce1b9b0821fa99c315930f49897042cc564e1b470856b449de1e9d048e5a3862b5a5d61043f9cd8460f60d1d1dbd9e704123a0be90fc78581c1252162f05088581416d60adb04cc5cd864c7a0a1914128b6f4678a3b4caeb0c23c42b5a0cf912e0893bc123a0d1d3850858bc16063427345087e3c626616530b99856cc18161e0b0ae587eac8342712105b582a6c3fb62cdf060d8586c3ed616eb051d826ecdb420c730fc985bcc13e609d939d0981841a4a1e39041c8774469f160618478877143c0a09050f8487a44eb021e310ad8876c43d5e1fdf06348590c117173a18ece856b2a7431581043282c5287430d25061c85ae43bb16da18b118dccc64660ccf0f57876141a4a17f90482857142cc67a210ef18561283430a23047682f2c2f961f930629831cc10e61de91b998c8cc3b520ccf0b3487abc13221d851dfb85ab476320b6b055d834942ff215c53d108304c2b0968a1850885814b24170a1856f83234de42162ea050c750414363cb110085bc86106220333b90cc9a459bd5721847682f2c2f961f930629831cc1a16088b0439877a46e6632331cad859a2da4315ad048e8c26413b955218508858143d3223790fc85648619520998b490c2a6c92430b6b3890c206ca2430c513090c7f844dbd41218fb882a242c9a0c0512f9538862c0e0b0705b5827ac1036276ebd10c7dc42c9209490ea48e49c2d595221840087dc4b6820c810f30825843ac216090f6387c9c14ce156704738339c2c0215a70f6c88bbcdf8140218fde855f418b21626b7e0c7b9c5ba60ba723e099f063c4a35c0a3e0d67043c7a1ebd045e8309c49320c5d3ce0823b417961f9305b985cac2d560b190be1820143c0579c19dbd899cab38346c10b13855f413220cfd0f4382e1c16d609eb0f0d87e443fc20a1106088f9628d8315990493973042cfa0cfd3960c7a1c170e0b6b04f58786c59bd5cc1851195d04a7020d1d1071892ec3bd20be90fd4823b417961f930ed985cac2d561f290be18780c3c4608051d3955d06120a23b923a0c2d1c704e1746ada0c7dc4144641410b4687a34131a16670b2b876dc2ade163f0b9f85ab43db215cb0b29859cc13560be91177832fc77e62ec4a0a0cedbc17261ed935405b9062b5a1623045e82af45a116641847882a6c3fb60d3b0f84857644f7172418fb882f2c3f961f930b2987b2c2e66374b0b565d1063ee231331b998594c54bd78418fb882f2c3f961f930b298282c2e6624a0a020c288c100a3d730f515be0611e216230f02824143e1216630b168d342b703166335c0c2af41a0608cd0af154e0665f23a84b1c0c23c42c46092d0fc48278c19994d818b1685b22eb031623042d8791c2d9279818b168598ab3036e811f77833f43dba1607197c82dac1a060c3b061c5ba062b5a1e8704c382dac3ed61607051d8c81412396a818600823c4d1026f010ea882d4416ae16d70b6e833e4e90315ad0f6e824742c0e0b6b058d825c2d1030c01047885d843ec20b670b7387e44be0316dd112f5bc064dde339f13af9ec0418be155f11775ec06180208f10ad68588c49be0afd0afe877f417fa17a30b76877b42b461da3194f8da6c19f2173506118a9a4111a2c7f0ec087f8418a2081b060d8286c2c360b6b0fb5833ac2dd60d1b054d8756c2eb615db069d85eec12f60c070ef582e6c3cb616db051d831ec100e1f1b04dd82f945bfe09910f4882da43e1215d104b8821c43b721dc5061c824ba47ff08fd0fca82b525bff08f104968adfc199a1f09147f834942ff232ff0abe8556470b20899067e4cbfe2d9e0b690edc856bc69ff0c8505d489ec43bd128ff8600823c43e920ac904b885754184208fd1f044adfe11e2092d0684857443c5a09710aea85b5410e2157d047e8306416d21db90ee2830e410921e990f5482e542c412c7f860089b7c10360c1b050d8586c16d61f6b067585bac3ad60a9b042d832ec12f60c07048d8796c14761dbb063d8201c3e3609bb0ea08759415222fdf1c5f855f419fa2fc10f5e825c4767e3e589c5fc23c42d9e393f06848acfc148a0bb104b88ecfe3ba2092e959fc23c41a4a297105c48755412e208fd17e04e4fe11e2092d066687c243aaa0c4904d887af412e20c4f04d4858c46266285f041c8594c149a1dc50ae585ab42d9a16c897efc7dc411e20ce1050883044189e1f091899831241362165304b885ccc2d661f51048487fe42c9a1588936fc300411e22e91042882a443d223b20966fc75ac153626f2926fc5b743dba30de946fc2a443a8130df8ad682474633e16070ff08fc524ebf0c0104788588c2bf21df90537833e41a4a0abb04dd82dac2dd61d6b0b0d8b97e10a20c51054887f843a812a5f8b998e2844f61225f840d82dac2c0e3eee9a2fc7a6c19d609071f774a17e3ee20a2318998f5cc2ca61ea30b998782c3d0a2dc299cfc56b42c460c3d051e8218c18c60cfd067c8a9a2633f0c010ad6824747e3e16070ea082dac15222468994fc56b42c4615fd0efe8557c3dbe0cf91b4d832341845209f8501826d27e3f15ad0f75827ac160e2eee9d8fc20043ce6168b0ef482fa42aba15c1058a4947e3bd20be9054e8d02a623f08010fb8856042f260853052987e4c18a616530519831cc11161f0b0b99859c414e20be90b4482a741212) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47699d1682002f6d30c0105208590496d3688104f35cda63b9e0a37117758da6180208f10ad694d242a821dc90614828a42c521e290ee385f1c2fce17370bdb87edc2cee097705bb85ddc2f02084104f685fb4156e1ed92fa482e4cbf5217d70f5e828442d320adb0b6d8276c16d61f6b04f582a6c3c8e0c1b04c3879ec75d21f91067e87a4411aa1f09046685552bf5331330b2985ccc2d6615b30f0585b2c2b961fab0f359bf242e6a0a370fb8823c4144608f9229482dac10360b1b061d93ca42d5a16cd29148242411121ff90ae28221418261ea30f319d2a43e121e910fc8833842b121f51051c85ff46b221e3d104c820dc104634ff0eb8856c43c6d74a98b1185a6c2b361f6b04f58776c158e1d470b31879f460661f13041b85d0c69fe1e36a794c7dc411e20a230b1185934149a09090f5183124f4421de30ae285fe410721fd906818598c3a8e09eb0acd8aa028a531f71054d8791cbc5216ad0b26970a4121217f93d1085712bc531f71051185b34a4520909044487fe42b8a0c130f5187f343cc65ec8a914c288cf44217cd17e285712b8531f7104788288c2c46164d05269262412121ea30eb2831243bc60bbb0f848598c19d61f4735c05bf263d6e49c90b5682134146e08f90b818323410620a39061d828ec12760b6b0fb5827ac15361f7b0f2385c6c2bf66ec90eb8831d413ea0b34a4e4c5b34e1920b6b054d8791cdd920a36af64c25d4de916ec984788588c11f217030646820c414720a3b0b1d87dac19d6171b0b5d8311c3e8e1d7106119e3241a4a2571068991326b7021f08bc64c7714120a1e0513849bd22e1930c3b051b823e42e060831051c57d2675f608f6b7a4c23c42c460a9b0bdd825ec3c8e1f0905f28598c3d221e7d0aea54d26180215ad36f882a942d4a1ea504d285a9c134e15970f9b821bc123e0d1f044f82a7c133e159f0fc087bb417da17ef0f6c90824172658490ee7519263d7a0a1104aa821ec18f60a7b0f3d82dac3ed60ceb04f58791c130e095b04ed8eba42b520b0504cc5612611f267f10f478c4cc2ca617330b59856cc3ae61f730f0585b2c2b961fab0f35948242e6a6b898b1193c24a5120b6b054d825ec3c8e49890b5685b3453320ad504c8879f42a9e16630f319aec293131f7104788288c2c46084d0b268293412121ea306248778c3e121663060882af4d7021d5513048231aa5131f7104788288c2c460abb043d83494110a15c5040287fe43d4609090ef1831242f9a16ad0426879542caa0c11055e88a229e1308010fb88288c125a17f90f02824142b8a7a210484859342d5a16cd060987a8c3f9a5651350482dac10f61ffb1a82833343c7a1e551ac883384163215890ff487ad46e660c7304b987e4c3aa617930f458df1c2b016a09847882a6c77322998a904c207cc41308313e045082675f60b9ebe04c2e4c2e060c8d053a82bec2df609fb0afd82dac3ed616eb04f587f6c2e360c470aad824ec3ae20c2304d4828e43d721dd8b3f8c7af414220955043d831ec3cf60b6b0fb5827ac2eb60c1b04ed95482dbe352210bdf87efc2ece1f670fab879dc19de153f0e9f87afc3cbe6e51049285f14184a1625066c85b64199e1f8f0b178c4cc2ca617330b5987dcc3c1616cb0ae587eac3cd64a71056f8dccc18e60a7304b987e4c18a61d530bc982c2c3d167d71042693dc410fe6f7184189ddc29ee33b7b183d5ddc62b5a0c8d0b8192dc4da42175d35b8cbb4418454b718ad6879943b3a1e751b7c878e2fae31f71051185ab4d7621e23040285714e8821d490fe69d9c41a520ae10f0c856242e321d9913f4854f419ca5720bb38c20042b020ae5058a859942e3a089d1ac8529c62e6a6ce11b998c4cc7ae60c730539825cc2ca61f9306298754c2b660af30ae585e4c10960bcb0ba98792c3d164cb1068e87e9416520b1529d885ab4d76241911edc8827ad7630a230f5185f3450bd53b1840087dc41446084d0b268293412121ea306248778c93621581068882284724d49b18b1182d04a6621663068196ac416d6081b19e987d4468c21dc10548833842f215ab18600823c43ad60a9b0ea087c2415220c110ee88e1542f214cb1840087dc4144671310476834b42c9a0a4d0fd4824243d467a21043e82964660a0d110f2e94e82ee6308f10ad682d1c2bc609bd048e8cf4c120e1dd1144454cc6180208f10f238551c3a8e0b6b0675827ac103608eb0acd875043e120a912498c30442f2171318b5682004180215ad04e1980c4dda21e470aa382dac19d615eb04758241c6e660c7304b987e4c3aa6179305e587a2c2b0208ed0f1085b9418ba1d41058a824743fc217d10ad285aa42c41603184008280410ca0d2904008dccc62660c730539825cc2ca61f9306298754c3ba616b30fb982bcc10960bcb0f2587cac3d16286b2b28823b4162a3db90fd482974136a15b5052c8fa6c198216450b8c5bb4610021f710ad68588c125a37331899831cc12e616530fc98754c2d6617930fa982f2c3d1615810476878842f520c5d0b728941c162a0909142f8569411121ff90f318d3fc2cc61eaf0ba199544123a0b033aa882dac1876087b0ffd833343d3a1d9d0eaa878e419c21f510ac45d5463ab60b691b8a5954611e21e07048387dac19d60b5b059d87a6c16d21f090ad887ee2bca31e910bc85b946ddc20c5d292892f82aca31f710b5685734139a09091fa885b44e4a30ae10ac45494610021f7136709c4443f4a7ee126888da6c684e0cf912e092a4418e60a730b39825cc3f260c530b298754c2f260d330f5985c2c10960bab0be98792c3c1615cb0f4582c54dd22158104f282d04832220e704268593412120c493d10857142ff2162f24909c64618021d6b146f8c95283230a4d0b56855d4413d6e9184008280415ca1fdf1edc822343e8626250bfe8308a952308010b11877a417d21da9049485ca41652162f0fc785814142209990ede8598c3bc61d7d23888560410d217a90f578333c2f0a09910692875645be20abaa388c200414461793052987e4c2ca6) (ReplayFast.packedGroup 6 0xabb04dd82dac2dd61e470ec38eba2be4b1e63048283494157616bb04dd82dac3ed616eb063d85d1c3b0e165535c0833f4109a6a090fde855f42d9a75510b5687a0c56097925847887714170a1f0906088255410f60c7b0b3d82dac3ed616eb0f238261c118e6b811d745e8961536159b05b5827ac1036165b061d82aec10f61e8704238751c13523d790b2a833f475d20ce1042682d343f7a157d0f31824141a06081f0aa78349467a608390b5c87d441846088d050f82144122245c50b568272cdd8a0c530f25878ac2e7a0b1d0b8e85ed28b8b1f710511827342b9a1ea305d5831ac3f261d530659822cc5a156ec58f658272c3f260c53047985dcc14b21f690b8c5ab16144616230f1e82af4c88a0a9b0b4d8566c16d61f6b04f582aec10f61ffb05ad82cec2af60ac70ea38598c3bc61e7d0bc285d0c3e261ed5069285b34122209910aa782da43b721fb905ec878c4f812081f31c08795419c279453aa2cae44149a0b4916e887a8af28b1f71051185ab43d9609cb0ae587e4c18a61653069987acc11e60bcb05d582acc2ee6166b054582d243d46171904848238c3ed20b290ac487ad414b23bd9052e82c52c88b08f10b119e61411fa6b8505b582aec1a4a1e050f8487a443daa157b05bd87dac2dd609470b638598c2e865e58b5c2c588c12f61e47066387b542cc609910ba19d544bcb20c11158a556161a661eb305a482422f30b08f10b1187714170a17850f848598c3ba21e4705b58596c187633d304d487f641572082311e456a16139a15cd190852a16fff24b690600823c4f20a1d5105a885d44170209d7068b85c5cbe026f05045e85b742b5a6e41048e85e142e861e071af882ee2de0b5ee9238296604120a1edd29c051c162b5a0ced0b3e8230c19fa1e8704c382dac3ed6175b069d8796c1476552105dc826a43b8a1fd8bc82c56b4cc0a08bd1177876bc1a5e2499186b823742eba1785161a8781492423714b302c23c42b5a16231177876bc1a5e474112e08a9a475d209a304828c35c586a08830ece82e142bc608cd0f8482a6c16d6081b061d878e42fa226debffcc2e4c50b55ff984009cf64164a17250f92832943eda0aa70f5385a5c132e08b705d787ebc2c3e1e1f058f85c7c193e169f0f4f834043f5a0bef0f6c921e4a3f271f9b3e091162a3f3168f217c963e42b3609eb0ea38d80495f21d9f054d8d17c16d6167d0f43833f295f3169317b187fbcaa3215cea17cc206c16d61e471b0097c043b3e169317b187fbce4b215ceac7cc2c5411160c8b054587a2c3f260c530b298754c1a6608f305d585f4c156617730f258782c12e6369105f4877a42b9e1da933e087dc411e20a232d3c87e4419c20c110f848312412121ff90ae2822144132094f0f42876643d460b190aa68258c2b1209b5063882742b4f31f7104788244413221e9104a787c24175208890b97824243af216850ae28586418b21fbd1534833f290f31ebd055e822f42d1e32f9299c8244413221e9104a792ae42b5a0a230b1185a6c3d36159b0fb5833ac13d60ac704838751c123a36010b318778c2dba0b15315c8767c11160a8b0b4587fe42d261f930b298254c17561e0b0ae5856ac3d4615c50be18558c110a3b32a55cc23c43e120889315cc7dc414460b15044582a2c2d161e8b0fc98594c12a61d530699823cc17561e0b0ad5825cc1212369105f485a142b8a08050b0c87a8c18b21de305f19b904178616dd0ecf54ce62b5a0a230b1192f64c4721f91040d82dac12f616070f23824742cc65f010ef187d743b3e0b150aea85a4c11160a8b0b4585b343f26165304a982eac2b9615ab0f5185ab42ac617c2b11cc23c419c20c110f84831243ee20c7111778767c2d262f63058a8222c1916168b0fc98314c12a60d330be982acc3e5615ab048485f0c3ff209d10f01855342b114bd99a3482a6ae7b30a23374c875b43bba17dd041e82a8c2d4609670eb38255c3aae0a770bb787c7c3c7e16bf04df82eb414be1ed933e09bb6688b20b8f1177830042b5a16230edf85a4c185e4a59055e822f4493232f928908206c18360b6b0fb5875ac1536097b0f238331c173616630bae87d74bcb26f590ff08315477a56f5986009ad643a820a910aea87b542c5a1f952d585ad6611e20b4126ac857543daa162d0fca87c2418620848a6acc23c4122209910f4887d3c3e126659061887e4c10921ecb042688ffcfcb316cd0b565796611e21dc50f0287c4c2c5a1f08b32cc20042f2608f30ac085ea410b14a59aa8c95162e4b3081b060d8786c16d61f6b04f58791c2e8e0b872c8c5516611be0c711da6511662b5a1ebd050888bbccf3243190fc8859f42afa081b060d8926416d61f6b0ece882aacf3315ad04c887a448b320cfd0b3e823544932159d0ece8255410f61e7b05b5827ac2eb609db1c8c5166611e21e8704c382dac3ed60a9b0bad85b6c3e120c19068287a62dd331f7105119d26415f216f90f7c8229c192e0937059b85ebc12de0b6f047785bbc3db2310b1177857bae93308010fb899fa42d020a5106048271c3bce08970f4b8295c2aae1757046b8335c3c0217010ecb87b64cf8222ef0f6b85a4c5ba61797368c8245ac63320e3125d50c663d7a0a111dbc833f2da334919124c822f4aa3347410fbc8a9a44b8259199d749a466120a23b8a48cc288c2c460c5d0b3e98064182e1f793ce08a9a44b8208ed1912833f4179617cb0fe5877a4157a1f9306298594c75761663068585aac3e161fab0ef1859942f860bc30f5182c547766177504f2580663d7a0a110b02833f4170e3df904f582a446c9167e9b1b485a4c3a8a1f452af485a342cce16570bdb855bc123e163f0a9f85cfcded20cbeaaf4cb3ccb5d20afd057382b5c16ee1eef04cf87cfc2b7e17bf37b4831fabdd30adb0b6d82dac3ed6160704c38fbbc2cfa0cfcad74cda444f623e7105d587eac10d61f930b298254c3b66088b0fe582fa43bd24f690f3087b1c3b8e1f270b538299c2ace1767067387b9cded31ed9117753da66266476904768ec7c3e51))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f08aa66c588c3c8e0cc70b3185d0c786968cd8b1187b6419b216d90bdf85d9c3ece17570fab879dc11de0c9f054f854fc2d7e087f0b1787abc199e1f8f38da8268c3cc60d0306009803419c21fe1060887644a31a538d0ad89513412e20b1b0b8d82dac3ed61d6b042d8796c147617470ea085b243c721e210b66826a41a3a09bd0af1821342d5a09cb22b28314c3c56173caa26c288c3ea20831056f859342b120cb3055985acc3f260c530b298212c175609cb04a5822ac3d4616ad04e68f6e42b6a1db50fd28580aa71b65f5220687d4410623461056f82ec42c9a0b710ac48223415661fdf062991714139616aca8c6c23c4125a6e0d041882b7c911a346132fa87c2417620b71054d85a6c111a0b6b0fb582d1c2af60a070b43878b4891a08550b6a827543bca1f7ca246c578cee620c550ef285b52911b1f710ad6831242b620909069985ccc3f26165305a982dcc3d960a530fe59443416d6081b058d82d1c16e24555044687bac3fbe09eb247a82c1c2d5a084d0af1878f4137a17192aaa82472a21b0c010eb585fac3a821e2121da5b83618021f712206831242b62090904b8834cc16361f9305b585d2c3d961d6b0bf58216c3a8216c90f1090ed42d9a2818a206c300411e265f50f84825c43d360bb11a50580362b5a7a75048882a443d223461287a997d412e21e310fd887f7c91ea6ed50fc987b2c2d5a084d2afa96ac416d6773106768cf4aabeb0b412cfa597d611e20b1b327a85c6ab3eb08f1376a91cd43f26084d056982dcc2bc27af52e3287c2415360b6b061d821ecc5e97af58bcd87e6c19d616eb0b1d859ecc5eb1e3914f88755412521e3d0b8c533d611e2081b060d993d616d61f6b054d82e6cb8ca1f08a47ac7dc4b50a0a22a87ac2004180208f10511822243e120a9b0f4d82dac19d60b1b061d823ac12e217710f1c875043f620c8d049482d043fbe0adf0b26905d42d5a09cd0f5182eac3f561f930b29831cc14a66674a0bac20043d9615cb0fc98594c2f261673333ac56042f5209e8bd3ac2004180208f10bc88206c18360a1b05b587dac19d61d6b0bf582a6c10b60b9b0f8d971943e120c490ad885b2412e216cd0fa885f4410621d41056f87884876a164d0b5687b2c13961f93062985e4c156672510ac050ed63ee209091580834cc1a5208650fc9831cc11160b1504f482d943b520ba0b8dac300411e215ad0b1193b5416d61d6b054d8216c12f616070f238331c2cc61de30ba1974d4caaa1f090444830443ba21791060d8286c3ed60ceb05cd828ec3e36084904b8821343c620bb10ea082d048e6a16cd0f89875f4123a0b0311e851cd610021f710b5687b2c3f26179306999bb542b020d110484574d6180208f1048882a443d221d9123728d1843a821f0905a082224d46a1e3123ea8306c14361f6b0675828ec18f60a870f8d90594adca25d0b51ac20043ee215ad105c825c46c320add0b8d831743afa1f6b0f8989dc4173616cd0fef82124109a16ad0f6587e4c2f261f53069987acc2a960cab0ac08a6ac121147d58ad6967542e361f6b05cd831ec150e084920b28213412aa1565048e875f43e2616cd376a8f7042d5959d5851189744a02a0c8d056f9bb543f261ecb3aa285ab2ddab55850fb853b563ee208f1040d82c6c3b360c3b0add821ec3ff60c8729f297e543f2617930fe9834cc3d66154b05e59bd5412220a910f488d1843e1209710444878c43f620909147987f7adeab77550ff085e42eeab08f10b1195954a52a09cb062985d4c8aaa176b047587dac19d60c5b0aa38598ccaaa49310f845555618ba3150b2aac56c49b0145558400830043a8217910f1082ec419c2158104b8834a43ea208310ee08219415bd56558600856b42c461e830ba18230c198616630fef8251c2a8e53310fb5833ac189215b1062d823ac120e16c90ea0824742d9a1e21068e822c411da0ce50f7a57e56180215ad0b1182dcc3d96162b294a85d0c1186166304a38551c3ed60ceb062d823ac120e091d068e82c0cf52a1791067087f84a6621d410624856c42d921e2104b885b34106216ad056f85934149a2b010b9e8ed42f52b0c01054887a443a82346111e854a56180208f10b1190594b22a166304a38551c3ed60ceb062d82cec11d65715054887a443b221d410f848d18411120849280a9dc56109a16acab8ac30042f220ce10ff094cc43a820c490ad885b243c4209710fdc85b343ea208310ed485ab415be164d2db28ac02b22b08f10ef19e85418221d910f84856c42c5a16c9062d8296c3ed60ceb0bb585cecb5c97a15847892854bca21f08a50ac22243ba20849042685d342d5a5015340a8d4142f220c01054891b943a8231a905635a05665561d650581878e2a02b1f7105a085e4412e209110f1887ec43fbe15cd04848ac04166617a905728314c11a60aa0a9f2c30042c46169b0f4d8566c3ed60ceb04f582cec158e08eb0ea38598c3bc6174320b296b942f220a910f488750468c21771237295b9612aa082314f851b9611aa1f550f8956b9610020c010fb88288c19c21fe10ea08788417621fb904b882dc43b521f5104188223415be1fdf31b296d942b021793052987e4c2ca60cb30b9987eac3d460a4d0b56856246f015b6586948219413d21dc110b8829cac6cb08010f658572c3f2616530bc9859cc2b020d2904f45159610021ecb04e587e4c18a617930bb98ed442b0141658ad687a7417795e658b119f6943ece1f57054f821fc2c5e1eaf12e092194f9c27265bfd2824141a4a0b85249093192b8cb0c110ee88bbe298cb08f1054d8b37c3e120c1b060887744119a2190a432c2aec13760b6b0b758586c59bd7fa584788588c2cc61785389082dac15362cdf0b0d85bac13760d250f0287c243d2215b13ac05f696180208f10ad692a14164a0aa50b5287a94134a16a704d387a5c2b2e1f370bd78247c3e3e099f0fc0831043dda0bed0ee782e7c3e5e67f105c987a3cd58a7a253c9297c94914a0d250f0287c243d2215b13ac082dac10f61ffb31048d412914b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25c104c8855f46c020cfd0f4e82af4123a1663046e821147632385905b58206cc24154038ad68588ccffa17ef0ea7893bc54d225c104c8855f46c020cfd1dac85af411ba166304228fcbacffb0c010ad69a774154a1ea50fc087bb4fbd953fd8eee8759c3aae0a770bb787c7c3c7e16bf04df8297c171e1f4f050891164132271fd8fe2828943c4a23990fc85fbf684da09c904e2855142e8a0cc5213e93af4c5fa1d670eab85dbc3c7e74fd0b5f58bf68efa54fd0f3087c9c14ce17673a7ec7b64f0f954fdafbe9c3f4cefa16250f6c87efc3ece44bcb87ec5a3414ae0bb704b791b74bf595f7d857c8225c1a6e156f236e961b2cefb437d3c3e51df610020a510f6382f9c192e09970b2b82b5c82d9437d8600823c43cc217610fb082384138e0bc7045387a9c2cce1f67057385b9c3b4e33610fc885ccc10360c1b0f0d8594c16d61f6b04f58c4cc3c8e16db05c38289c40621ebd1d74509f610021dc90ee38779c166e08b70bdb829dc16ee416cbc3ec56b49d7a7ebd050e82bf419ce0cd70ebb85bbc3d3e173f04df87efc2abe33611a13834cc2e661f930b29831cc11160a530fe58c4cc189e0be90ef4828443d7a092923b4876a4953a09990476829fc144a0c690fd48efbafd7b6abd3f6e833e489794ebd8eee8559c2aae0c7705b7858fc8dba71ccb55ed0cf4c57a44bd295ec7de4185d62bdae5e912f4f97b1f790493572f6897a1e250fbc82f3c88b20917208e512f6da7a773d0f6c85b642f7e17670bab879dc11de0c9f0a9f85afca2da1f8ebb9ec2004fa7a433d117785efc2ece17570f3b823bc193e153f20b650cf6e03a17eebe9ec7c7c45de16beb69edfb743db271dd231e9c4f4f3ba5a1d3e1e87c7cd3ba0a5eb89edb8f43e3e763d1534897046c0252dcb71edf0f4bfba5a1cbb1ec7c7c14be603d0617518f62d4e15a715348970490ca3601348e91164e4ca52dcbe1edd0f418e61f930699910f2e87b0be90ef492a74887b5ddd2fee9b174b7ba091f042f87f3cc07b25c124328d804e4c95fdd8f4b8765c122e2a6912e0921946c0272652bae56f76d8ba33610bd7831bc4b8248651b009c994139d5dddbcee9977466c217af34ee831bacbbb091f34ee8217af3bb1e970ecb9a7764b823601222c5c7763abe0b9f1c2d91164ead97edd8bb385d5c3cee08ef0a9f85afc10fe46dd99b0834cc3f260c7305f492a743bd152dd84008288ceada489d2bae855b43ada0bdd041e82a8c2d46095705c782abc66c20d330b9987e4c2ca60c7305b98294c3bd2290b19c455d7610021f71362e85a043d021e5104a88202418121757046b87804182e0b17332e82fa43bd20b2905d4831a42c2e08ed0abe82f2c3f960cfd0fc98594c3c7a0ad305b9875cc2bc23d50b32ec31cc14e61f930629855cc13e616d30f9c8a0c42bc21d830ff48aacad8bb08012d0e9467418e60a730f39825cc3f260c5304a98754c1a66170b0b6985dcc2b561e8b2d4e85f0c1786759d19b0822bc2b1e17830fc18c8941652387b058e82c542e3209e5050085782eb3b1f710511827e4191e0b2f0bc18c89416520b1d048c5467617d21de9254e96a74cd3a336105778323c64660b2eb34ec2cfc115e32330ac756a76175e161f19b052a7610020d330b9987e4c2ca6088b0b5587f2c437217c305e18327412ba08ed0b9287c941629489d840087dc419020a8104b0875841412160904b385d9c11ce0c2705939947417d21de9059482ea418d208ed0b1382f2c2afa1f93067e82dcc3c7a3f72b28ec79cc556609530ec18c8ead23b162f222c830bc122e0927208ec2004b43a421d0b9287c94175e161f058a8cd8473e2088aad0ec20042f9209370edb8fc2463123360a10ec78bc139e1fcf19b085ccc2ca631330447590762b5a0abd067e8578c16ba099d124c5c076180215ad059282a943d4a16a70f4b87cdc2f5e091f0f8f82a7c133e1f810f768cd842e661653189987a3cfbdb67f12324577b612ba08ecb6f6c3004125a44592a7698bb416d61d6b06638b37c8eda7721060d8286c182217050fb5833ac75d21deb054387c6c2ff608bd1728825c4151a0bb11a3887502c5db081b045d821ec5d2215ad30768588ae9db15b10b64553b611e215ad0b1182e248eda0b6b040d822ec10f660ed8f828278c157a0cfd05ae892642b3a1655046a821428edb08f10ad682a6c10b61f87332087c242eba15b10f4885b24caaa0c2d0b615d5b6149e0c7f0fbb832fc3dce1d9f0af7876fc3dae516d98998b80466c1416d99b0834cc2e661f330fc98594c12a60c7304458294c3f960be90ef491da411da3b1f1fa2509b6bff20c79056287914168a0a7904bc879e4b0da5fad25d6561b6194e0a970b9b821bc19de1def05c987b644ebd5fad8f338795c3f6e0d1f049f874fc117e0abf062f87b6449bd4bad8600856b4a25a0c290514878a42f8e17e70b3b825dc2eee0ab7047b828dc3c6e0b930f6c992b43ba27aad3d9683494157616bb05b587dac859a0a3b0681820e2f55b08f10b1187714170a17850f8482a6c2b360b6b04f5830ec3a8e083906818598ac95b08f10b119dcb43b8a0b850bc287f641876163b05b5833ac15361e470fa391322ee5b7b2d069287f6441a216babd96c23c42c4609050f02974b43b7215b90ba1856c445115d2d84788588c1676173b0fb5833ac2d360947052d9a4b63e1216630f4899552a25b15ad0b119c734eb9a0a1d0afe877f417fa16e70b6b85bb43bda1fbf0aaf829fc125e15af05c987b646d360c2336e691f34905a17d10ff08efe43b8a16051b7796f32905b08f13be6877443ce226df040d82dac15360d3b1bb45df3677f20a390b02826a28f9b165b1c138796ab79b0c010ec087f8418a2081b05b58756c1a760b690edc5b73618763827051d5d7362b5a76cd05cb8769c3abe17ef0f2f87b6479dd71cd8ad68207416ce0b570f5f82efc17261ed919cf5db36bcca09250be283094d1997acd8ef187a8ab59b08890b088ae248e6972cd8ea582aac12861ef4a166c23c42c460a9b0f2395334f302) (ReplayFast.packedGroup 6 0x8f10b11877143c0a0905389987c242cc61db1173052cce11e216232a9987714108a1f850b3187c24120616bd1628554ce11e21623069283414160a1f0911c48598ae26708f10b11834943c0a0905148c578ce2c6a22eeb719c288c135a1ead05268b582cc670bab0fd587e4c2ca61fcb14cd528ce2b5a1edd0b6e82474146a24eebe19c2c343faa6fd31ae587b145db227a9047682e946b715833914083002d06717610fb087e42e0673f690be1540ce2f325fd3042c500ce18023b21047857f4e3d0a0c7cb7e9c7f544b554fd3840282cf411c557d3855b9534cfba633610b9987b642ca60a5326a998f4e10021fa117bc5f74e10025f490fd083184cba66f530ac05974e3db278d334e99264c8aa569d384008288c3f420c610ac085e4c14a615530fc98594c3aa616ab0fd5820ac2bba0bc3047685c1c3d060b8304c185e0c16d615b70f51878dc3cc639e8aa69c2d6411b21f592b915e34e106e58d384c88bcbc440948d385b5833ac15360a1b2c495034e14460bcb05d59818adea70a230bc98294c3f261653050585d2c3d9616ab0fd585f0c17861ffd060187a8c600e17e30b565354eb0a61ebd05088ebe42d31455384008288c4c7a6c531071892ec17d21de90fd485ea411da0bcb041587e4c3aa60cb30b9585aac2aa617c30ac087b0415821e030eb18558c2b127840b629c200476f60be90ef4832742e5217a91c425614e2fae08d918998594c2e66336124c995a4c3ee20a2318998838c497632331b018594c629a0c0b0f058232c3f5608ed2c3182f2c2f9615c50fc98314c2d563b730be187a8c4cfa1d491dd95264e626616530b998cd84832756933b495fa4e170e711304f587a4441817693b18c8dccaad2728253ce059a4e2b5a791328908d80414360aed0af69e20aa5270c0105489420a85270c01047887a442baa08c904b882e8475c16493bad182fdcffc57893bc898d802b127085117488ee629127157d04c887b5412f6157b05b587dac1036169b3ef15dc4e12e20ab9061c59c4e11e2097b0abd82dac3ed6081b0b4d9384aa6270abd267a833f42caa08511748821ec19aa0b6b35045944e157a1fbd067e5e44e3c8e7a1305b58206c5d217113847887a1c170e0b6b04f582a6c3c364e13974887c22ec271e910b168214454322998bd09c23c43c8e1d4705b5827ac1036159b2109cee6410a17c13847890e8c1a4a23990f4882aec5d2220f2a209c55f413221ed50abd85dec3ed609eb0fad85f6ce0457fe384138583c13ee0b0f0ff38205c1a1e1fc70607877dc19ee17f70aeb9098cc7c765e321f1c7de42ded7de38478826443f0a7d02a6f1c20143ff21d4d15425978e45de486536e691d0454d225c10b879a4846c0216933d7185bdabdc74ee336f68b0d29dc708f10ee282e142bc608cd0f845eb8e11e21623393287bdce2c60d2504429ed8c2cc61e63055e9907419fa084d0466855f42cfa1f09057b8926418921759068e8988c2e8a33612fd185ccc178616530bc187f2c11d97b6384788778c188a08450f8482bdc11121dd10bac9158c2f8617fd061c8776492421fdaa2b1c288c2d5647a30fc9820147ee171638478856b42c4609050f028598c75d21f090f3e822f42c5a1e91124c85d743eba5e590aea85b1c2dd60b7aa131c31e445de486512e085c3c6c0216790b7b9c9943ded7863855e9a462b0c70a23040287fe43d461d4d39205818e3d46098304765fe8e92421d6aafd1c26ac8f46165304e48e142af47157d04c88be628f471f710b55826ac3f26165306998782c66c224a0a1d1c21441a4a21090b0d5b68e52e21f08a6d1c2e0c178575a384138205c161e0bf738fc85fdab3472af9063d5a68efdfa0b590f628231411b21f5929fe95c8cb54646a3395182a3c3b1e5522a351c33bc3a7e5522ad51c233c3c9e174f3b115ca8e11e216230abe9a28caa461d8d05c687e3418be1ebd04c8889e413aa2391043d5a28e11e216230afc877e417f20a6f0508826443d7a15593a9187a62ae470c010ad6830a41452162904bb82adc2fae08370508826443d7a157d0b4c82564ea472df1056d5548e2b5a16233b11828f42c7a1ebf0b2f8233c2f1e0a1104c890c643f221fc52c118206aec474223301187d5c2dae0b972d11c285c3c2e0a1104c8855f4e3fa4318a111c300411e21f610fb38769c3c4e0a270abe87af490464318ac11c2dac2bb61558a411c289474f17023840c826444ff160238600823c42c466a830bdf87efc3cee08ef064f82a7c2a7e1e5f0fc78333c142209910fc88206c1836161b05b587dac2dd61d6b054d8216c3ab615db04bd8581c3c8e0cc70ef582e6c2db61dbb063d85d1c137664433a61877143f0a08450f848598c119a1dbd0af18755410920999043a9330e144232aaba61c300411e215ad0b119ad0c2efa0b7d0b3182474160a1dbd04cc82aa43f3a085d0ea08578c12aa08cd0baa87c24136216c8b5a1c75642ab21da92b219450c11e215ad0b1183414160a1f090b319d6042c5a655504d887c4c2baa0cdd0bb45450e1a4a6e8304cc833e43d5e0929043f92e0c2bd156438600823c42b5a16230ede87c642b7a1663048e855a415ba1d410f6a857542f2a162d149085882c88715ad0b1187f14144a5a83043f9e60c3ab21da9374187abc970615e90494826643b7a15bd0b31824743c260add0aea52e0e14460c730f3987e4c12a60bab0ad585f0c17861d830bc187a8c3ffa3224bcc1c56b42c46161305be8598c123a1dbd06718266410ba1d54b741c30042b5a1e6904b487504123a15bd1f7c56a0ef9c21622b541c56b4da0616ed0ef68557c189e16cf0508826442afa1f91218c8286c17267883867587c1c2bb968839a04833f291070c013981856b2a1071da10f6a5820e1036161b0f0d88e6416d616eb04f582c14153615db0f23826ec170e3a491d745cc0e8a064459055287a94cfe17d038f84830443f216d03b081878943ef20bcf04479140e180215ad222c82a943d4a1f810f7691922c20715ad0b119500c3d1e098f0f87893bc54d2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea504d38227c153e159f0f7682fb4173e1ed93ab587834dfa60a350bf7935ac9ee662aab50dc56b42c46541b0afe877f42dce1fbf053f8308cc1d62ed10f6f5506e180208f127f585d843ec20b670fb38279c92d645b30b0382dac10360a350fc853faeafd67fab0f5f55fae2c4658eb043f99bac15be08310b8192bac2ff209050ae2947ac141a1fdf0bb882c6c19360b6b04f58791c2c8e69eb8b3182d0c184571eb8ed8900caa3d76fd33f75907ae3baa4d6abf75c7dc414462d6b15c587ab41826213ab375c7834dfa61e5f061a9abae9ad635eaa575c56b4106217030bb88bb442e36089b061187dac2dd6175d051d8221cbd5609dcac75d83ac3db250eb2b35916caa1d77f6b04ef583ae3c1a57ab1af55fdae2e6a08312db582834187e203333b5c75ac1536646b297956daedfa657ab16b598b2ae6d70c3b051d82dac3ed61d6b054d85c6c65e14d6b8bea9ba62ead70c010ad682a94134a1f810f7694822d2d71ed90f5f525ae3db21f66b8b5c7b643f7d516b8478833243e92085105b88f2c414354e6b8ad88efc416e1566b8600823c42c0e0907058382dac19d609eb058d87a6c3dd60b710bb89b1ae3ba217d11b705d1aed24251213235c206c14360b6b0675875acbf65486b8600823c43aa20b510b6b9f62aff570a3538e657eae3db224eeb7d5c23c416f22e68bbd5c775473e557ab8eea85f543faa5220bdd5c56b43bf61607189085fd2e75716230aed8791cfe6543ab8f268258c3d295dab85118560c170675ab8f5187ff411d965ab8b118598c65f22770acd5c588c3c721fd906418b0143bb161ab8511826b450221eacaf55c76743c716eabb4d18783cc92576ab841885c0c18460c39066187762b5570c23064d827ac2c8d72ab85b58581c8b6562abafe599fc42e6a1e0d0f479ae246bd574aba615828d484da66333179881ac3d5a09ad0426998ac9e565fcb19708a72c54362f2aa795c8cc42c467ff938958757c1a5e09d724328a9a44b82474139329a484910671630ed78293c1a4a641d1919822142cc627b10ef1821148081712b8600823c42dba45b30483833ac3d364e210ea882d44e901662b8ad68588c143a15fd0efe85b5c2abe0a7f041f82e4c19f2369b04468308a985715ad0b11820343c1a0a0d3ee5828742bfa1dfd0b6b87b7c14fe0b93067c9adc2bf970c010ad682a94134a15970fc087bb42fde081f05cf8773c19f20b9304189220cf8117dcb8600856b4c5960b93067c9ae2c154a09a50acb8207c3b9e0a1f041885c0c14ea0afb0b7d857ec16d61f6b04f582a6c3fb61dfb0f238331c2d760c47049d9bccca16562cb85cf8757c1a5e0c3f04eb8277c106a1f790418890c4c6960c730fc985bcc13e609d93b9092194d2426d8b153489704e2c60b6b06929c9943ae2081b3ef1876bc3c62534b941887b3ac6971de90ed49452c3d9e373305d48293c3b5e1ebd0b029592c3f62167d11e48cf64a315514b8abe9592c149e32330ed787ec43b0a3dc9180a5592e3d7a1605067e8561c7bf20ceb0bd887c6c3ae1524b8400875143e8a369113d88f9c417561fab043587e4c2ca609530ed98222c3f96313305f4877a49ed21f2d2fc5d5e2c2b8217291c3583452af1708010ac087ca419420a9d068a5ae2e180208f1067c9bacc3aa20b513ec5c75c4bb173c3122d95b62e16361f1b05b5833ac3ad60a9b050d94bcab31716230abe82114d105718b8f0d94bcaa31715ad067e8eba42afa0b5d05a6892643b3a1f030af182d1c118e0b6b0b7585d6c3db60c19193858a2e3d7a2278a145c58d4196d7c8b844582a2cd9171f930b298572cba15548b9ff485c5411ca5c0abc45c2f2c3f96688b8fc98594c3d9617330fd58ae2a811735cb273989ea4135a1ead17d487e4c1116242aa385ceda445997b0b8f658272c3f260c5336858792c10060a4d04da5f42e3da215b4ae85c5f5495e56d0b851182eac7c0a15830f515942e2faa69a2a285c288c2f860bc304018cfc292170803247a5c42e2b364572a885c288c2f260a530aa987e4c2ca61d530b5587eac105617c305e19682e1806080330315282e180608ecb905c320c2cc5520b8ea882d443ae1420b84d68eae43d595c0b84008ddac2b014c0b85ac824942f8a0c250b129a02c3db216beb405dc02c3db20976b805c7b649fe5500bbeb98a86c1796158113a587e4c5fd54ff38fdf87d9c3eae1e770477833bc193e0a9f0a9f874fc3d7e0cd90b6c8333c3f1e090f17258f8ac3cbe0c351e8d96bcc10fe66f31899881accc6616530b17826b43d5a173304268a72cdee20adeb379c7914168a0a79346656bce12f24192b579ccb8473d54af3869982eac571552f3851a8e7cac5e7080130799c3cc3e2a17150b298339415ca0a530fe58c22af1e709ad0f56829342c9a48f4b879c5ccc2b963d6ab079c222c15161f930b29834cc41d54f7384d687ab43b9a7972b3b9c2f2c3f961f930b2987b2c3f566e32b9b9c294c5c023beab1b9c23643eb25a22beb9c20043e2a1715043287e942b0216e50476515ce2c6a26f2bcb9c2f34572159738408880c2d2e708610bd085602e2e70c730b3987e4c2ca60d3305d58572c47954e738bc98294c3f2616530f6585ccc3f5623cab539c588c3ad608eb05b5833ac168e15470b318241456a14c738eb582dac2cb609a8b239c28c410914473868987b0af0e716e11bb8561ce17062668b439c349490e70abb0f5d82dac19d61d6b054d97ece3e3632f0b7d9c2fa449f20bc30ef483274bbd947b3864697acaf76754b30aa956ece111a32f0b5d9cb824148d4bb3a2d98581c120e0b0705b5833ac13d60b1b0f4d87bac65e155b3866187ec4177145b39388856b2f36708f104238591c16d609eb054d8326c3e120bd10eb857ace766215acb759c56b43dba16dd048e8581c120e0b0705b5833ac13d60b1b0f4d87bac4fc25f32be59c588c2f0a0cc30b318240c184554b38ea9820ac11d944b385a1828b43b620c230eb887ed417e950b38b81820c487420c22bf99cc0cc2cc55f33997882d7ade67) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d70ebb85bbc3d3e173f04df87834e04e68270eea87f54e2d6155f3fd182c3c18c21fa131e985e4c14a60cf915349b62c3f26165328909a48414161ecb0fd58206c18365bb31b4882dac3ed6083f05cd9a49c11b21f5906278dd642d9d692784788288cf84e35010444859343e1216ad0f4885b34139a6a3b0f51856bc180a0a791618857142d9e08850abe90c64af457c278478831242b9a1f090b5683044109a3b3f042487814125d6827a2fd98f4c161d702785879c5acbf0e1ec522435ff1e8b661607048382c1c16d60ceb04f58206c16361e870f4d87bacbb8e0af904538325c12de4086aee3c288ca58e0b6d0bb685bf413fa08e705738235c15ae1eef0f9f8343c3c1a76c731e985e4c3db2457335fd5db1e8d8e56c78eea87f54ca1546c7ad6387b64e58d5ac78ed28eaac78c21f14b963d15cc12bd52c7b86385a3414ce0a5705db8787c3c7e0a0f0f069a31cbf0e0ac50f629492ad18f63d33f83917eae18f08010fb89ad1c14a216510aa883024138e089704ab87834a7f61d970f6c915cad68f63470f3087b1c3e4e4086b1a3db51c3ace1d570bb79021ada8f4d8705ac87b14118a5e470b338595c181e1e0d046c87d64a20e158f05a787754b0655e478f0695a1cfb0e08d90fac9b11cdd0e63d322fd877543faa7b692c368e7cc172e0a171bac8785ad88f08012fc382f242f920bc705f3834dc17ae15e90b398594c2b960a3514ca91164196d5f87b04398e1c146a69a322fd93fecfae60bcb0fe587e4c2ca61ecb0b998b7aac70f1fd50ed29c41afb0f15f704138205ca5e54d87a2c3857dc104e081720435161e3c1a61870b338595c2ade51070eea97eaac30f0cf90f6c95a1cf50e6e8785e382f9c1a6e52f2ab43c7a9c132e1faf29795ea1e180208f1224398f4c8bf61dd50fea9eda4b0da74870ea882d4412e17487a24398f4cef5645faa243c2004dfa66087051a9efec8bf64ffb28055821e2faa2e4aa043c7b64a5e57f078eea87f54bf596f07972f830029e0f4cc306005dc1e180209a104dc821c28e0f08f10b11875ac11d60b6b067582b6c15761e9b046d8551c1a4a1d8505c285e1418321f092cb98598ab20f0a793c825a41ed2e60800a483c7694f00d7107a7fd87c52a20f0c570edb8587c167e3f0b060787b2c2b961f930b2985e4c17960a8b23fd5a81e3e821ed0a503c2c643c321f1d0b9e5881e189a1da504ca82e2c2f161f93062982eac1396369114ca5e01e2eca1e14ac03cda44e1e568078400832cc3d9678f3055682a4c3e8a55fb26fd923d29ff7088b11b88cb82aff7084b34458312a8ff763d33eb95efeed34615f737555afee12be1f930b258eaaaa7f70c4d0ed28b66c2b6a36911f308592a9bf778733afdc34842b0155fb9b4889044175545fb85298e72ce6e559fb8f6c8243ad3f70a4d3d668598ae3f70c010ad6831c446624b7b0614828a43c5217c70bf385cdc3f6e167704bb85ddc146e08f73e2d913ec101a0c8d04469bf4c3d6e15b7055b858d4f47544fba86d82b1414f21e373b6d87b642b6e25310fd885ee41a760b6b058d82aec108e1d710611877442fb27aad069252dee2b5a1623211d989ec143a15fd0efe85e8c3f4616e70b6b87efc125e0b932f3d9bf4ce2d6155f0b1a9e36c653e5a3b3315579ee101a1e0d05069436c18461edf041f829e42c8e08310ad7827ac3f6233f2b13dddaec3ece1f57067782a7c3a7e1ebf0b1799eec124a5a830f238551c3a8e0b6b0675827ac163608eb0acd89704dd765bb3050687f7acf7755bb32dd9bf4cf1b61e5f26058f46c90ca25c1393298bcc3d5e1fdf053c82234a1b555bbb75d996ee101a1e0d05069436c15be1fdf053c820c42e061eaf066196aac2ee16ebbb7e993aee186a1e5ebb5dc2e4c146a08f10b1190aec2bf21df9043787dbcb93552bb86929caac157542bbb8e6823c42b5a16230b6e87b74bc76091d0b0382dac10360b1b0b2d830ec96760b8d239d82034191a088d37e99e36c3ebe5a3b0eef51ceea1b60ac5053c9db6c5a614b3baa9d974eae6770c01047885d843ec2496b0fc8574ee180208f10f6c9a0ccbf55553b8600823c43aa20b510ba882e041a2e09a9051c8208c3ae1413b841885c0c3c715e3b8acb8773cead61e0d37e99e36c7a36261abd1dde36cb4773d1b35795a8ee11e20a9b042d87c24170a74eca11dc2e7c157e09e70697821fc3bde0bbf04eb829fcd075783b8b66859342d59683babed82034dfa61d5f0f6c858d4f1b63d1b17259d2ac14f24a84abedd436c158a0a790ed787b64cbb675db3d6d87b2c2b961f930b2985e4c17960a8b28ed5d76e1a6679db0b995976e17561fab3cedc7e4c2ca6088b052987f2ca3b776db061f9336c13be1e0d3eb99bf4c8db576db85069bf4cc5e646db8eea9e36af5b774db061f921cc6f364cdb04ef87834dfa60a350eaf89704e4c94cdb84189636ae9b70a0d16b59bf4c146a78db8bea909b2b1b71fb10eb882c6c16d6676aa86dd492c626616530b9985acc2b661d730fb98782c119616cb0ae587eac3cd6655aa5adc7dc414466fd328f5857143ff20805048487a8c2f9a41eb0f565956ed8b67c5b272d87efc3ece1f57067782a7c3a7e1ebf043f99bac6b620adea72dc2e4c173e0abf04f3877bc177e09d7053f983ac833609df0506890c4187d7c5b84bb82e4c11ed6c5b8600856b4cd360c290f1485f1c2fce17370fdb859dc12ee1777051b823dcef361e0d37e9828d4d5d5779b84788588c3d6e17030418828e418760a3b049d82dac3ed609eb054d8791c2e360c470afd875c41846419b0506856dc2bea0b430ed8831d441e21662a0cddbf4ca3d60a350ae2935ac3ff20805133c59a6e11e21623264d95c6c2bf21df9043787dbc19de09ef0ef79726e8b661ed913145326e11e216230ec685e341a3e093f0e9f822fc157e082f3075916cc3ebe16070b81820c416d60afb063a55c6e18024b1b04a082d5c3eae486b04eb52c6eaa360d2f0693858bc145e1dcf0497983ac8b6627e10be75546e180215ad350d82a942d4a) (ReplayFast.packedGroup 6 0x4b3306119f2cc3b620b4305225013eb8ae08d931e985e4c14a61f930b298282c3f56369135479f63c3b8a0a370418904ec45061770bec7c34942ff2498f053c828dc4a621e370b8187ec49cd679b306115263e2b8a5e8f05b582c6c2ee20831051b57a3e14460d3b2ad9878dc190a0a85041b87a8c3cc673aab547c2aec3d760b6b067582a6c3e3640d6be47dbb5c2ece17570f3b8327c153e470f067c828343fbe736b1768893447a423b91058d82dac3fb6162f2787c588c2e0676ab04829a7aa8e1f0cf929078243c901e450f31e98294c9ce616530f2f97d9c3fbe24d11804830d4c8d66f06a287c3004c74e1e5f061a9a484b8ae1f8f05089583c16d61d6b3b908b37c3fa240a0ab07c23c410361d9b0fc887a443e120bd106828e822a41f1dd52407830043faa1e5f34909fe8cde0e081b050d82dac19d677210f8d8b342901f0c252575858baa01f4e7304d69fbac2b8a1ff914a85bfdeefee0adea7fbc23042b0177f78638833e4c4ee1e0d37bb87f7cc6ee1ec504a282314121e08d90fac87e3c199e68f731e987e8411d2179304298294c8bf61f9306298594c3baa17d50fea830542c961ecb0ae9826cc2be617330fd5892042e221e5f06759fe8cd2421f1b0bb882dc4df561f510f1887abc724e0cb90b56875d42b6968f7b1c39821c3cbe0c3534d1917ecc5e61ec5393b5bddec6ee090f046c87e3c8aee45fb31e998e9c3cbe0a11061a995dc18a1637784879a5dc3fbe457722fd98f4cdfa66ebb2cbb595ded242646aa2bbc77543faa5977ba358797ad2ef717722fd9c9dae2ef0c010478877543faa1e5f3fd19a48473e6081b050d82dac19d677210f8d82dc4d8d6162eb93bd8f4c7a3662f2b13bc2d642f8a0c25283b904dc1a6a1f7b047d833ec16d60ceb0b7582c6c3d360aeb2dd9541de3fbe0c0d3ddb917ec9ff65f670b2987f2c8ff659fab3dbc75ac15366faabddbc7754a76e59fb320b85b643f1d53b7860087dc411e21fd50f2f967ec19b263d3066785e4c10a60a530f2987e4c18a6165304a987b2c2be617330fd587bcc6d226f37345b82c6c2e361f1b05b587dac19d61d6b054d82e6c14361d410ff085e443d221f09044485744121208490ae69dc52d16f177105b8878c42c5e09d91a30856c4a66e1eaeb79bc30043b020a91319b82dac16360b710f1882ec43d5e09d9299bc29e4506163378fb8823c41536085b349b87c24111209090ae685ab42c5e084d2d585a4de3ee20c4904d882424f07616c8a09bc56b412ea1e0d28eb877543faa1e5f2cfd83364f1b60c6131e9830542f261e530fc98254c17a6164b0525896449fae17b105488579416e20b1b05b585fac3ab61dfb3dd582e842fea0ced0661875a29faf0c0104789675c1636171b0f8d82dac3ed60ceb0eb582a6c17360a1b0ea087f842f221e910f84822242ba2084904269f42ab3af177105b8876c468c2162ea8ebd075c3c1a4ff2a0ebc78348bf663d32cfd5bb5e180215ad05c99d05c164a0aa50b5287a94134a16a704d387a5c2b2e1f370bd7821bc123e0d1f0f8f8227c133e159f062087bb417da41970f6c828d4fead60d78ed2878d281af240904785fd5e3afe4f5705fb5bd5e15ca2e28a7abc33e494ae17ef2dab91d5e9ce663d331d356d5e101a1e0d05068207c143e7e5728ab50d5e2e0616050418829d415f616fb0afd82dac3ed609eb0fed85aec188e093b28595455e2c463d21332b8598afcaf1e7d05a1820b44ee21df51324875eaccaf09030ee7820c42ee227d1053a5295e2d2a59970f069b15c91061e8f2e2bc2364c82d6c57863098f4c102a0a150bc98294c3ca6097f0f3f87e4c2ca6095305698562c149608950f1a855fc16fe1fff0bff82ffc3bfe15ff04ff87bfc2dfe0aff067f823fc3efe177f32cb8286414221de10b3f5965eead61dcea2cbc5e4cd1160a52accbd220c3d1e08d9320b98f4c8bf65fcaa0cbc77543faa17ef0f6c833e417ee48830f479305c11b2154f320b85854182a63d33f499e44c2f26085305298794c3f260c530b298254c2c961ecb0ab587eac14963691368b9bc5c75d27a172fe55bc5e14461e630f518773cbf9609053e09945aca62665f5042685dc42d5a1f5104e6896442b696d17851183234111a081f050f9e85c19fa3ae90fde8798c3d4609cd0f428284c2d5a0a4304268773c3e5e0905298982e14be497a1785118588c11fa0abd0b318778cec261ea3338982934fcb20ad4a60bd224c88257417bfd593f9aa82f16053b555905e143271faa20bc20042e826fe6ac0bc2004144617410fa0823043b2a17b5058e8ab82bfcf37c9064a5bf9e11820994a7f3d1a9c89ce080d0f6c96f9c19f2486aadf3c33e411e216233ef3857e43bf209ef295d5f79e2b5a162334f3857f43bfa17a30b738308c141a2151041f5a79e95ce1e670faf828343bbe41e7a2d98581c160e0b6b04f582c6c3dd666e7860085dc416e21fd13573c5ec43a814ae78600823c4d9ce17610fb097c0417215ce78eea9eda2d9cf0a0d275392ecc16bd54e78b31912cc3e1144e7bbb382c3c2bee0a0f22d987fdc102e0827067c832344fc15f678fd59601adecf09650ff087952eecf4b670eb38755c2ede1e3f04df9ad9e9d4e08dea5b3db59c15f208a7064b825bc2dde5d67a753859badacf5e670b468299c14ae0bb70f0f87cfca2ce0a353f8398e9cbf595167b1e99fc1c9ce60a352fd65799e8cce0bc705f3834dc3aee4ea70b5b5199e9b4e74670f938225c3f5e156f0f779719cc74e0a352c365719ec7a60a352739961b2e8cf7da70f6c828d49f4e48670b739a19ebe02733aa433c8bbc15fa0ce7066b87a7c2e7e66a737d3d39ccc7a54fa7a3d38271c19ae67a7a75385e5a8f4f7b69117782bf419ce1e9f0b9f8ca7cc74f6fd30f629022afb4f1f97067c8323490d54da78eea9ba9c3db27b692cd385b5ced4d59a78600823c4f6d276a70ea882d443f2e0c8d2ec5855c2dd4f1fd52c3653a9e19f247b2bb53c7f54ded266a7b8b58ca7a8d4f16233fe382bf42f461fa3067385b9c19ae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x747f8bb385d5c3cee0c9f335f82d64124a0c252cfd833642db20ccf0fc791efc10fe5fdf06628cd845c0246cea3dfc5a4c12f2162f068691b3c9d5e165319b08782c119616cb0ae587eacc43e4b5b31e987e842aa6510b28079bd4c3aa60adf0bea892ec1056083104768ca143f521ee8ab5fc31cc3dd166bfb65f821fca97e162ead5fc206c4222646aa55fc75ac75e20b6b0bd8876c410360b1b37ef5b2fe8aee4f3ea65fc791c51a22060aa5fdccfc16360b6b0fed8791cb5065fdf2787833142d8a3361056f8243c3c1a4eaea79fc3434f27e1e5f3d9f91d5c121d7b3f866285b1466c24b3fa7578243ae67f177105b8877442fa217b138f5574fe11e216230ee2824143c0a692cb29fc2c6c75361f1abc9fc30d4e8d5593f8b559b22c1355493f8bcf83434a07d513f85bc87bdac27f0b6b0fb5875ac15360c1b2979538fe121a526ebb1fc76c4cc7d563f851a9bfbacc7f1e910616821442d92350b040d528fe100217250f928587c163e1d9f05f78343476521e14ba1fc310c3d45543f8b7b825e41a5d443f843f833e46b627c8eb41fdbb5c177d483fb76b8279ae07f60871d7d540fea21663d32fc3500fe1a1a1ed929ef57f7ef91e6ff6b7efc300411e21771062882f043b124032bdefdbb5c14fd5bdf84228c0cad7bf08f73e2d833e4c75d53dfa1ef828d4dbbd43df856287b14943d5ddf8f868f482dbbf0b5532ef5377e14460b830ac189f8acbbf0c71310f82adce3be09c304bc95f4ae3bf08f73e2d833e4cdbe0a7939b4878dcc95a1dd13d569917acdbf0a230b1182d54a9a64eaf250f90e7c2ffa445f33d7909b4182a1fe50fd098f4cb1a6791339cf85e4c10a60a530f29820dc3f260c530b298254c1416164b0f65820cc3a961fab05259a97cbc3e1e830611832343d6e7e5f0f518778c139a1e8505218598c2d5a0cf51f38878dc157a084d0f1885fe42bc617b912f882d1afcbf0a2305268758ce6d215b51f388b0c43ea208853b96878dad4bf0a230f1a822d42d5a09cd0f518758ce6d23e711618822143c6e645fbd969f04a88bf15b73d17822343d6e5f8731e99634c10a61e53041b8314c12a615f30f799ce7c18461e83129883214175209d90b9c5ce7e11e2084724698291a873f7e9f0adb9e8bc3d6e5f87063098f4c2f261e531df587e4c12a60c1505e98592c1496419f92c889892fd3f1f7133d7909b43fca1fa131e99634cfd2679130bc98214c14a61e53041b87e4c18a6165304a98282c3d960a6b04198752c2ad61fab05259f47cae3e1e631d74878f43d7a17d704028238c7ce2154d1c5055c7e14461ea30f428290c7ce21e370bfc9f04ce6d264ad0ee89eab2fa3f0a230b119787c3c6a491f0f518778c139a1e850b319944c1425491f8fb88798c149a3ae90b56878f4540d5e1f8fb88288c11ea16f504e6857343d46090904588301458614a1f8ea287d14da9e524ab10fdffbc11261693260f87f54b5dd4c1f840087dc4c3de1fd523ab859442aa21e97052b8555c2eae1ed729fd9199affdf1fd521f757fbe14ca09b4b7f7c26442afa34690ad68756c2bb61fbb04bd87564152a5293046e85da2c7df426f051150fbe83de69ef2d7791d5cf3de1e610f638299ccdde1766bcf7d6bbcc3de4756b4f7c2944138e0a572f7785d5ac3df77af0bb3507be3e4e089723ab57bbeb5de66ef376b9debc3dae4756b377c25e476521ed9257756bbe3b8e1de723ab52bbe10021f712bb78258416c216a7310382e9cc9de1fa73e5e9b5bac9df2ea937b785f0c17860b832ed5823b417560ba5058e87e4c17161594b7b7c288c2d5624a904d555dbe10021f7123ab859443ca215510f4b94fec2f2e4d6f042b9b5bcbadf1f79048b5b5bedb16726ea6b7cbaa4bcde0b83047682e943c2a17750f5687b2c2b961f930b2982eacbb5624f8af37c288c178616ab04d587e4c2ca6154b05d58572c15ea2f2904d65c9be3e1a626ea937c313488dd626f980499b9a84df17830ec19d6aab8df3f6938198dca417861ecb1f30976aa88df09ad0ae58594c1356470aa437c26ac1785706f85d587eac3f2616530b559368cdf5f1fcb2505893e2ef5f6ed70f7355ebec3560bc2b3d7d8bccc95e5f66bdd7d3abc12115baf8bea917eca75d4bafb1c387f54df4d53afb1e98b92ac75f0a0d0f06856dcb59e1eb6b6d7c32b43d96206b0fc985e4cc7a545af851182a8c2d463360b4d7c7984138e0bc7045387a9c2cce1d6705739babe66c24eaf869985ccc3f26165306398222c14a61fcb331752abeb95e42af27538283410cd42af85068783416bd5caf85068287ad95f0cc519b0912bca95f17333257c8414c7a544af8b62909f2f15f6ed7066285b14915f088d269787984138e0bc7045387a9c2cce1d67057385e9c66c20d330b9987e4c2ca60c7304458294c3f9608272e7387834c7a62c6aa697d2ecc164a16a70f4b87cdc3e3e099f040f95b3c1a6617330fc98594c18e6088b052987f2cec5f0bf70f06998bec7a656c716355e8be180217350b8696b3cddae1ec904e4833142d8a4c2f04a0921aa985f0c010fb898f3c2c821e6104e382f1c114e1ea70b338759c15ce09090b998594c616245b30b038341c8d9e0b6b0b758289c1a4e0c3b0423820eca82d63cfbee782fdc83cd7dcfa7679d73cab9e1e9727535d73e2d4e4ea6aae7ddb3c2e66165327539673e180215ad0552826943e6e1f1f04cf91b3c3b9e43570f4753b3e164a4ea6bb67d7accad9f17af048f8cd828d9f0a5331e98c4cab59f0c010ad68772418520a290b14878a43b8e17c70ef385f9c166e08b70bdb829dc16ee734f066285b1466c217330b298294c596263d323a7828dc62661dc53d2785f5a8e9f63d3051b8c4cc2fae160526a75cd3e3bae404f0beb9993c9a9e1605051b5b53e7ce263d2a6a7c23c42c460d2535d982aec2d761ebb05b587dac19d60a9b0efd8791c2db61f1b054c832642d7a08112a735993e3b8a0a373d27c5c0c1062413b061d828ec2c760b6b0fb5833ac15360cbb0f238331c2e3616bb062387d1c3ae2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2f05b587ec43bf617f4de50d887c17eddca18be185ff43b9e0831053a73286100640d2c650c288c2e6608b30b298754c90de24f937d7831ac42d1f8a1cc5087f55e1421dd6cc50ec2843faaf0a10507722863faac32163207c28612f2e340d850e02854142621f21f1adc8341431fd523ab857db01430cc519b0bbc843faae3410afb7bc863faae3416d20bdc831e43090505667dc86a27eb721840ba7483ae430c01047885d843ec2086724b587f558c820b91050d833ac3e36d3210bd387c357a420d26e990e0484198a16c55190da6bc104dc3218ae4939ccd20dfd2185bcae9037a431f79041885dc33a430c71701087afd7c4217df0feaa9484121a0cdf34b5bf8834a43696b6320bf88419be81210f648331466c217336d208594c2d5e6d8b062587ec412e225910fa8a480302434e7354e07f8863e1add80df10c58353c41de2184bcb35033c431fd56320be5052842b6212739ba8836c43174506628cd841a6617330fc98594c2d560a6b0fe5a0d041785ea21b8798dca46b923f6951a08594c3d9609cb05a2859e418660c4b05a587e4c18a61e3504c585e2c2cd6b741064aa0d057b8215c2ca10c2004189a1da527fdac0846e524e730f658272c3f260c530f0a8262c2f16dcc0d810c33151281d021b10397f9cd00de0218400a2d04198a0b4504bc859e43faa0d0d63208d7249ce63f692cfdb47043f7e99c17ca09c3cc6e523ca90b2987b2c13960c33062582d2c3f260c5304c585e2c2cd6c1c1064aa0d042b86bdc164e0878d37b8308010fb8b1704124208b10f248560411ea17410460833942b2a0b1d04767170610020af50b7a8f8441a42b780cce0c7f7dd082a9c1e7608200393830c4d0ed29105cebf61e14e8e0c2c3c2dee1ef75d60afb03838317655ba09835c3c29bec184008203ddf021f0d0ffbb3b063b4a299527fd878543d960d210fc98560410961f4112c894feb7583080138798dca4795216530f658272c18960b4b0fc98314c1316178b7660831343b4a1e156e60c5d941a42f780f660c23c42b5a1ff70f1a820c4146a6d8b33e08970412e215b14ba0875ac2ed608eb057582dac3ed60ceb0b758206c18760abb062d87a6c10760c512e9f87c2410220d2505f085e24b3561785353985e7498e5b741ac39bf504563597418400830043c620bb10ea082d042b020d210f0a85bd4174a26b2e5a0c300cbfdd8b41cb20834343faae34166a08203bc683bd8123ab68d066b923f6962a060d061706fd4184768288c2b065dab0f51824f45911cd41cf208cd85bc81f541869985ccc3f2616530b5587f2d8a8317c32ed582f0bf2830bab063587e4c3aa61ecb04598cd846e51894184e48cd841a661f930f6585aac189a17c32485832b3fc830c3b309f828ebbc83276b2e37679062e6608b30b298754c3f9624f92437831acbb55964184ba834350c829c40e320c7f55208186418feaa89052081ba418fd882dc3b4830d330b99822cc3f2616530ea985aac3f960c6b0be198fbc1785a24185879ffbc3f420c610f64827246a019c418feaa410510821ec904e485b1466c20d330b9993abc3f26165305e98312c4b22c8414900ac103d0830adf5420c7c35df01c841b50382003108347572c7fac107df021f0d0ffb64107408233612045681061a6617330fc98594c11160a530fe5890abdf03215139b596afc997e9d80fbc0c32556f0344170ac075e073b021ebf34b5b76034f030c010be0826a30f030a230626938fc66c20d330b99822cc3f2616530ea987b2c49f2486f37d7831ac195a08030bf18aa437b0316c5375777606f1fe0a2ecec0c7dc4144692810f0485c9c3e2e093705d7875bc11de0aef05f887c8c3db2ea0125d9831bc2bde1fd50b4983434dade166f0626876958302097904fb7060613ee8181eb4087e4c111616ab0f8a878542f8663d306308aca418067bb2eb40c5e4c10960ccb05e598f4c4b2227a92d6387c54195a299506018eaec3f9a16c5047687d945be592818511a12042dfa09fd06518239c11ae17bf0f6cba8049766095f063f85a4c1a1ae48136b785b7bc9033aab1a4dba0042c9584818fb88288d6e021e8d04c68319c18ae1db70b0f828fc2a7e1ed925d9ba804197e085f0b49834343faa0cad0f6587e4c2f260bcb13d498f4c181db7018511bf40417ba1fdd04b38255c2d7e1ed9750092ecc14be1dbf0fea85a4c1a1a6d6f046f831343b4a25611f78916bc73e20b8afe80dd1fc3db2360125d99c3fc2d26ea01448083434dadee5015300a6003ca0308010fb882a0412c20b6105d38569c3faa62070662ac403920316610f8a624062b8e15e74c006c40610021f715300aa00412c20b6105d38569c3faa0c4d0ed2826542f161f8b06298594c1916486f37d7879743c29a601840087dc42ca215510af88765d24021796f500c30042c6a0c51255f994fc3fc26ae705b86480614461fd50626876945b3615b506628592c3c961f9306298332c19560bab06458272c3d56450b065682f0c3c2a17e30fe687d942a859801b6b7aa003d00339f119b06a006f5fe1ec904e485514198a16c519b0834cc16661733045987e4c18a616530ea982f4c18e6088b0b2585aac106615f305298312c3f960c6b12c8820041a1a5eff38ff85f2410521f01065882ce42c6e1fb136c582dc2e3ff0a23331785f0c17865a0b0ffb57bfe100217250f92834043fde38110b969f42af5ff7cff2e7f877dc12f262ff3c9f82fbac5ff16950fea928faf9ff78ff061b573fe89fe09790686940fcc43e793f0bcf513fe2dee78ffb6c59ccfab1ff1fd506268fda48e1570ffb7bf87b5cdade78af0ecf87ddccefd6f7fb0f787b9c198a16c5373f59dfefafe6d7f0662829e4ddae0d2f0ed7915fc3c1a4cdb04ef5f5fedade78af0b875b5feb2fe6ed722bf87834dade09dea2bfd887cf27e1d5eacbfc5b1466c20d330b9987e4c2ca60c730529939fc9d5d6e7fa0f3922ba9cff667f3c578783413bd667fa7539c9bc163646cf31e982dac149e0be9069787f6c125216050418966acd0e5) (ReplayFast.packedGroup 6 0xaaa1047674b463ee20a230bc98214c14a61553288587e4c18a616530ea98282c3d96172b0b5582b2c3f56082b37a985f0c178608ed2ed58260c4a761e02cc68c5a5511a1e8d1846c87d648445c8d184bc940fb11a3c0d104bc8205cb3f64262c868d3fdc3c29e0d18b2982d2c19e9c0d1f7a887b64102ec65131b9a7d46c7a6703ef7a8c7b655ea3c65167a8d9f049106d75131f1833dbaea363d3381f823643eb26d02e3a8c27b42fda53df0eeb6ed4750220ab6eda8ea044172d9b5185478793c2afa68a2e5a8ea04410bd8b51866082783e6a3a8111fb49c5cd36219351d4088765bc6a31e3d0f5e8fdcc184d8351851185d2c2d56b4510be182f0c2f5615630bf18314c3a9a0acb06019377c3f99a551b3b99b8cc7cc2b950fca8eaa849415b95185118222c2e961ecb0b55826b42f8615630ea68300c196a08ed0fb28785382a308010640aa0442b4dbe51851187a8c2b063420f728d0eac1445ae51863ca5a439ca30a230eb682f743fba90610b49be64528a20a5ee328c5e4c14a61f930b2987b2c2d561fab5a286a946f11645973e459522be4a308f3067987e4c18a61ecb0b5585ead68a182518511834643c3217630b9e67146b27e4f730f6585f0c17861f936a286d146af5e17c2ea28c300d994194518511825b43ada17dd041e82eb418da0923483085a4c1a1aa0510b076214611161ecb0b5587c54135a0cb50be16814612f21ed90b1a994fc18e267c146c894af54f226ed931e985e4d6b221f934bc8c5cac2d563ab2d3c8c7dc417be726f046fab644c7a61fa10bc98214c14a61f9306298594c3d9616ab0f8585ccc3d5a09ad0be185934196a0909164d8e0435b2348831da682e3b1b2308d9244182e3b6b231f710bc98294c3f2616530f6585ccc8415f9918b4a94af5dd220cc50b62916bc1a6617330fc98594c18e6088b052987f541a1ade910b077fa46189a1da51f7877a46c7a6252b17957ba461a1a1fd513868237c18e2ee61542082f7b2d238f110406aaa442e6e1fb70b3b825dc2eee0d0d0f6c9af7b5523d2917148833bc1a1ab291b76b877bba5231f670686920fbc52384910bdf87efc2ece17570fab879dc11de0c9f054f854fc3a7e1ebf7b88821fd49220a0d5bd069247b7420c0d4230612461a1ac890fc48c29443d8e0be7064b8595c15aee060e448fc18546229ae130f79ef7cd07ed061376b87b5c3b3e0b9f04eb82afc141adba15788f7e84187dcf11b76b87b5b1e231fd565887dc462f7e17670fb387d5c3cee09770477833bc193e0a9f0e9fbe6833623dd110b5b7ac4610020921045872c47e62209797e887cc474622a811045b8327dc6236ed70ecf68c463b921e77376b87ddbfa231df70aebaa043ba2308010ee482f242f9215c705e382f9c1a6e1f3705db831dc3cee1d77048087c0410dac211062693fec135a1ecb04e58572c3b961f9306298594c3aa6084b05d585f4c2f161e2b06698242c4b22d6110abc825e43b4ac900eb08c288c18e2a2110f51b68443ee253fb054487b43b42321a9051188dcc2cc21f71046c87cf43b4a53fb0eca832259081a211840185f0b8423fc114108c25e42badfc118f6c8575c17861ee90fc1823643eb2163705eb87f5c16f21d85061b8581447320a3533e091c1cb065d81186738335dbc42e5a0d408c7dc520220a090b048239cc43e1fc6c808c7dc41446fae15770bbb8412f28de1057c85be43df208a70f8b8325c2f5e096f05b7823bc15de16ef40b08a6543d5a166f6ef0b4f84c7a6310b06389302c11b29361064774f862f2615530fc98754c111616ab0415a6d841785dde18f37831c43e1aef810fbc8273b1bc308010511afb842dfa08d70bd6829b4437232250b5587aac2b561f9306298254c2f260bb30b4598f4c3e2a17150bd2856041942389b1874857a37dc343ef062ba05847e15eee1f370bdb835dc30b370bdb82ddcb5ddf6e18bdf85d5c11de153f3cf779b87e0c2d061376b857bcc43dfae1e3b0b2b8565c29ae1859b823bcddae15eee570c30041482483f0fb36cb863baed2e1d17082a7dc5c36ed705cf68b872b4217bf0fdf85d5c3eae0cef0a9f874fc3d7e087f5dd08d7249ce6f9412fb38dca4795216530f658272c12960b4b0fc98314c1316178b0f15a118410020a23062687694920e7d73064a8d0a5a04244175c3085604167a1d3d0f708248415ca48f50f51823b410861ef4e3b0c7f9de6c20d0f0607827dd16c19b6185c185dd411da0ba50f0a62d8791429e20f9b0c343c13ee0c0f72d064d8612f20a35127799f0502c21ead0b66ae5843f260a0b0b558b54417861f590fc18593c165e09910abe82de43b0a608304286e5862b5a179305e598f4c6452310b047687d641a3a164f048e826442afa1f5d1e34605863d961f930bc982f2cc7a627a8f730c7dc42c1e09795e3082535d4c21f93044587b2c2d561ead05e1857342eea09092a5785c53d4c308010fb885e4c1a6663d30484857343d5a15cb0b2982a2c2e2a6f570f8a6f186100209ad0f658272c2b961f9306298594c2f26178b054598f4c7de26f570b8a6118615bef8618646910fb70c30801062687694fae658170ac082b943c29f061b76b832fb60c34a1f0b8774186ddae0c7ec830dbb5c3b7de0618b49b968340c31fbf0f5f858bc3ef2ef80dfd0dd0fc11d9dfa18638bbe04101a621f0fea83315c681f7a1867c9726b6f431fbf0fb382a7c3fbec3a10ae4879e414c27c32ddd0c205db7430c710eebbf6843f7e1f67067782a7c3a7e1ebf043f87f7c19f2c3a18446bbe0307434cbf2d417f686141e59fb0afb8783c2e1e0cf905c982c3c101eb5a1bd179e2bbab436ed7055f65686ddae170ef2d0c3435ae42d1a0e2d0d887c3c1d85a19be983003f3430c794e906e6873a421e25067e87a1c170e0b6b04f5875ac1536718ae8d0c30042b5af8a1055285a94134a0a1f5e508331466c20d330b99822cc3f2616530ea98592c2d560c4b0fe5831ac4b22caa1040f8313596823bd95550ca5a41445caa18f8682f0c2f86dca10f4198fbc15f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x716339328b0d43bb2d3090bae911cb0313092d04baa66c4151a67b705937ba261002ba890b9287c94116e1faf0b8f8327d5ee21dd56344c7f5417defa898f6ca5423751382894e188797c121e510b6d68830d56a1263d334d1a21443d5a09ad0fc98dae305131ed94444bc225d912089f74447b227a9128c89249f85fdb1913083547b8b23442bedd4898ad68588c187a0a3d04318318c16ce0b570b2f858d530e1e889843785fbc106a9508c444ef885c0c1f0898600856b418520a290b14878a42f8e17e70b9b87edc2ceec750cf84c56b42c460a1d0b0e82bf42f461fa3067385b9c2dae1d770f4f826fc2dda1ded0fdf9ef7c13860b0f79849c5ad6611f309a5d78557b661308355c1874c2611e2733f4184830e47a120970c184c300411e217d10ee8879c43a821f090af29d8fc15921ff4da84c5f5538a1d50984bc82c3b2a130801450482f242f921fc905e382f9c3e6e0bb7048087c0410da1e6d4108ac4277ae272c10aeb8d8043ee20b5524419448417ae081b046c82dac3dd2175b0639829cc10321f930629b26c413a608f3069585b4c2ee61e2b0feba0944a0662aab0af06282610028f71059285c94194a1ea704cb8787d7ae272c11b00bf904180215ad049692194db16512134908206c18360a1b05b587dac19d61fdb04bd831ec2ff6dcf179788eba4117a08fd124c87d753fe21795052aa1684cb566f67061082a342ee19ff1e7b8af5c5fc8272c11b00a57c43fde08f10b1192194a2426921040d8306c16d61f6b0fed825ec17360c7b6e78bcbc475d21663047ea77c50b421ed5056a9bd9c3d22171336d1677c611e20c550fca8573ce2c664733e09831143e1195f18b9a8588d7ae27fa37f209cb043bee4865289091164d242081b060d85a3c16d61f6b046c85fac3ab6175b0fed825ec18f608070bc38206593629cf16e78bcbc475d2166313e487e550de215cee378e5dc42d5586f186009c58ce4ca7c130eec8311410720c3904109c643e5e315ad055e833f42cfa24990ece826742b9e716339328f223b9e31f790ae7673c6180208f168788798c157a0cfd0b2a825542cfa084d31c0823343fc21f090ea0831243d2209b1131182e84110a1d6905bc90e8ba1e33ae9045e823f4cb5685a1056a8307c3fc216cd3d859dc543ca9af719970878539ee309790efb63dc74ee209a70acb8347dcee197718fc985bcbcee30b555de869dc796e20c7904bc859e4104e08172a1f8283cc07a1ef6e5b8e15c566e2503f05076cdc726e2a171041364dc791a208172885b3d4386e3f9510be160dc6160e2a017ab86f5c62a8e23214eb8c791c3a8e0b6b04f58206ce215f5718b038241c16d60ceb040d87a6c8ae5c5718beaaa0c30ae308f10b11b45c43b1a1f8d0507bc5c43b1e08d957687c5c6142259a33145745c7c2e208274138785c704e2a171dd18ba34507a18171c13885c9c192e0937059b85ebc16de08ef0b77a6b85c4e292710b4a827dc12f2f2710beaaa0c42f2667c10fc99220c14160c8f046c8b543e4e338f95938c2364e3f20c8ec938e70c418dde2718eea858d550220c6ec138c56b42c46a8710ff682074183a0c3d051e8559c16ae0c770f5f9a0fc1386b8710eea858d55022165edc38e61c57342165ecc38dcb04cd260cfcd438c30054f621e4104a087b1c17ce1f570b6ba5ec56f62f7b10b4aa6345df620979040b7bec6102e17d5541898dcda5a1f7b1ebd882e5b6f636ed704eb75ec716c2f890cbd8c77542c6adb50d3d8c20043ee2a1b10ab0875843b8e16a70bb38339cc3de0ba749d8877542c6ac150c9d8f0ec582a21fd50ad370ec63f8e0979329f92194cf8248833e5e8a9a44b82726f0fd39448410360b6b0bad82065936216274cd882c9ce4ca0926ccd8c7e0c6e0238312437726c62b5a57a30abe9634c108a0cfd046e9b90343638ab10fdf879dc12ee0a9f056fbaac5dd63ceb14e1893aeb9d63090f04bc9887d4d621fdf063887c3540c1a6b1b3d7aeac5bba263d334d16eac62faa7c8b22cbbe8c3d563f861043f6aac63cbe1fd5697062ac62b5ad3315188a8ac505621e1d717068ac62b5a161d3def60ac7f662cc31376b8277c2e1e621f0eaf858d4ca7e4741243299f0491060a4f2e2b98f4c10a61e5306298254c2be61ef33f499e44ca2426921040d82dac1a36175b0aed820641a5e233139378588c1062786339329c58c13b209710b31876bc1a4a25710f189dc1cb7be534afd98c31e598626ed72a1f85c3c14f21daf310f8757c2c6a603ce998c2004138686310ee482f242f921fc90f9b875dc2d6e82115698c288c16aa0a350aeb99f052c628e310b4a9220c17ae08d90f74831cc14e616730f3987e4c18a6165304a98212c175617730fa58572cbece15ab0f1a9378cf7f61fe50be18246412c6be50c718c32dc3faa3f6938b9b08432c6309b736c587c357a420c36c318c2d55d461fa31dce8aa943746317d5632894ebb34630bd554087a8c777a2cc31051aa28c73862ec31058785fdc3fee91d167a8994fdbba2080f0f86af4842ded9c318feaaa043d86309795218a00c398630c010ad6830a4145216290f1485ddd8ea1a4318ad6ba0c42dda1ded5c18dfe8cde0e7883050d7a0c79062af50d418d8f4cf7f5c831bdfd98f4da5a21f59046c99f04c20648830fbc8223b0063dfd10aaf87f55b021dfd1e0e89887c927efbd10fcfb5d44db161f0d69689c9bdfa421f5905e2958fc3a9dfbd1eee8b5d4377a30c010ad685a943d4a1e1d0acf82fdc12f20a35310f85fbd2ba2154f0faca0f47a5a29f50fee8c2adc3faabb50eee8c5e4c14a615530fc98594c3aa616ab0fd5820ad8a8195d18abe82644982e7893218c6174619e60b2b1d8d6e7461002a9d10bb28248521a1a9d18bea95fec3d9a17653879878d5c1a191d18b1a82c3c84c5a1d18a9e8238b83a30c010ad6830a4145216290f14b1d43dda365e30bfb6bb4612f246cf27579887c2ca61e0b0b658572c3f564b5b31e9b19442faad2d0ed68c7b2c2b961f930b2982eac1356f2d1d5509bebb65a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6b0be1aaa8418063bd8e28cc7dc4146a99190f63b646719420908cc8ce9065023259fb648cc7dc4cf821fc70bfb8242491060cf76d20944fddda18119840087dc5194233610ab0875842b4e1ed933e09b62cdb9a486534909220d143224f90b2987dcc15e6e35120108249c19fa1f79153462866124e1f79153489704ff465121040d8286c16d60ceb0bad87f6c3ef61dfb0fc385fec10320d3554c4b26c43f4e81890b1369066189a1da5040087dc50f02096105b0826541716178b0fc587e4c18a6165305d587aade5a1a019840087dc4144616810f40829442ca21e5104a885544138e08970f4b8295c2aae0cd70f6cbc7a5e7d20c4d6d68a48043b4a0cad04e69c1bc7cd2e768f9f4c765c2c6a486533e087f9c91060c17048b87de454d225c1393282c5ca2424b83040d82dac2eb6081964d88585c50620ba904f9857cc3dd21f93062982ca42d5617cb0bd5acb43e3d31dd50b9699f043faa1d97243287f9c2faa7efd060a9e44dced215b50b258245c3f261f793932827cda8a2219af374c20043ee2f9690b4087a0414a216510f28825442aa209c70ef38225c3d2e0a5704ab8555c2eae08d7066b82bc42be2cf1104e1a9da43baaf4e94e188765be9d316950ff3b6b443db217d534d183054cf826dcd2432af5c4e582512134909116410360c1705b5823642eb61fdb040cb26c42c2ee7690bfe8300c497609170fbc9c994e2c60b170eec820e417523c50f3b4fde241769a769c9a885a55b5a209ad0f5682134149a16350f6ca0dc57ae272c11b0091f348e82a55105118588d06a269210fc9827cc17561ea30ef18304c2fc616630f9c990743dc60b17041285b8c120a5ee2fcb4c7dc414469f09413482db42eda08a3047382b9c15ae0b770f778267c3e7e15bf0bdfb4184437209c30b55826ac3f2616530bc9834cc2b96926904d687ab4189a164d04af82424179a0835553498f4c1a1daa698f6c8343ccf8244590427823647bb592698eea8343c3db2c2698feab15c304d308015034826043b920bc90be487f242b8e0bc705f3834dc3e6e0bb7043b831dc3cee09010f80821b43cdaa31104e1ac1a5e6a20cb72145bea2360d31dd50f6c87f5562120cb6d034e552595c2fcc94d6487d5c12ee0cef064f82a7c3a7e16bf0f5f821fd37521dd5067cb6ea5f75267af0fef7eea6111a83a137fb76ea6186aaab0cdd4f6b25d0520b59049285f14184a162537fb967ed7052088d0fef9a3dc182a1fe5275798f4c19b216d90bc98214c14a61e530aa98333c3f1e1f9306298594c12a61d530659831cc2c961ecb0b95829ac136615f30fd587bcc105681294d54706a616d61d5b48547faa618021f710eb58dc54417208890608877443c620bb10484875042b9a168505a496b3412220b9b160c85e43355315ad0fe18208d01520b6b0eb58756c1a76aca9062e82d743eba08dd047682ca43dd20ba95e1487abb59530c010ad69b4841a3a159d047687ea42c5e09d9619487abd21521fb91b8a879c417620c110f1c875043c7616210b7582fab21530c0105b4876043d426336c054c7dc42b5a0a230b11824b41876087b0ffd82d1dda526d21068e87a742b3a162f0f1c87d442fa21dd17e94833343aaa0ce1719482424189215cd29989a7ec2d59e3298b26904842b11c32986428590c2e71fd298f318578c2c06084d0bda7b4a6180208f10ad6831743eba08dd047682ca43dd2162f05d4878e43d5e17d10f38877443f720b3b0f9d87dac2dd6176b0b4d87fac3a821f09044882e8302530c010ad68288c12521ee90ed487ea4175208ed0f57834743f866d2105ae87d7578520b6b040d82c6c2cb609a953c0820842f2209710488878c4724e16ad04e6857343d463f510501a874378531f710496825ec180e20b91b8a878c42b6208890484857342d0a72cd05a48778c122223c0dc14d17ec111a72770fef7a0a619f26dcd2432994fc4b825a8337fb822343fbebac96ee48243cc7a608530f298554c49de692128908314c12a61d53040d857cc3de6082b05b587f6c198e15ad0411a4f24123a0d1d0476858bc13b2726530308f223279315ad05ae858bce4ca1dd9041c87714df01ddc98fb8823c42b5a0a230b118243cc7a6179305299a484a2427fa30fc98594c10360c1b0f6585ccc3f560b6b0fb585fac12f60b9b0edd831ec9e0e1d9d36908237416ba1f5d214987c2411120c110484857342d5a084d0526875543d461de30b3187b8cb8ca162edd64da3dc121ddac9ce188797b3593b2c90b9b822dc3f6e0a774164bf74365939061376bb8c456522d5a16aa4a0b26106abcc8fe64c771cc3ddbcc9eea4b8d2520c2683f30f79bb5dc622b7b105cf85c3daa921ed933e08a9a490ca25c133fe9a484149e5f87046c91b3cc7a61653289085e4c10a61e530aa98782c3f56081b0fc98314c12a61d5305b5831cc2be61ef3041585d6c1032c9b10f67834bc144671633932827641a4a1daf044282ea4586217390f7482014744ebfa0f1a4c771c2fce08b7053b859dd7a931ed96618775262c4ab5490ee385f9c116e0a770b3bb30c36a936ed71e987552738621d5ecaa4c288c1386f2490ab68777417ba17dd0fee820f412ce1d670eab829dc2ede1f1f0f1f85afdf3220a5f0b0787b64a57ace510eeab15c4e5827fa34eb88214c6c020c5324329220c19e6512146c88206c16d60c2f0bad9c99410320aaf64d8884ac3e9df2498638820043ee2ee890540879842ac21d610f638771c3e4e16a705338559c2ece16010b78877c53f12c1510b4a87f1db5a21ead04d6829343db2163533e0bc9454aa20a230b11a0d4488b21f93061382eac11b21ea30ef18304c8042af88cfc4c7754f97a9788d7c4dcb057ae23281067e7de263c960c530f5585f0b2f131fd50bea8569c3db27fa3153492194db9a653f33e09e44ca2424459349087f1cf7f6081b050d8305416d60ceb0bad87f6c3ef61dfb0fc385fec10320d3564d88589d03121fa754c485f0c2d561eab0fc98314c109617d30f259067b531315ad0b1185ff4124e) (ReplayFast.packedGroup 6 0x1df90437bde8355f3bcf9417cb95e5c5f2acf90eb387c7cd6cde2f9f2bc8229c2f5e5d66c17cc325c3aaeacf8de7cf95e414a209c70f4b99e9b59f3e5795c7c82c942b2e081f2b678323419f21ed90b998594cb39e0bf6dc7cedde419f2df7972bc87b648b66160705b582c6dfef2c0f934d793a9d5ef1c0f98506ad684955dff7986009482c11e1df79f2bc82034191aaf798ff785adc2ebe16df70ac6dde619f2e579040b916cc3fee0c8d041389f83f6f3168d052b82edc3f6e096f0f0f878fc3e7ed5a13f83833142d8a3361069985ccc3f2616530ed9831cc11160a530fe58283d1af3080131e991b3c3bd25f8b05f4795e62e6a1e0d433c85a4c158a1ec504e2b2b854622fcc94d70af9e43bce17e70b9b822dc2f6e1fb7053b859ddf9b20976df3ce79e520c216becf3ce39e42f7e1757064fb59e31cf3cf116830b8c454cf1d679d33c854fc943e090ed33cdbb5de0c2b060c33cc7dc41446e1b90f0482be42df209f90b938229c3e2e0c97049b82cdc175e17af04b7875bc16de08ef057785bbc3de20bf1059187c8d23721ed976dc827dc12f284790b1abe1e308f3b0797c3cc31bc189a8161540887694195a16c540c0b4f857f71b0798b4aac9c57f7217930fc982b4c16e6162b5ddc6fee6c7a687b90fc982f2cfae6168b0f458254c3aa615ab04b985f0c3bd20c031d5d61ee618e6088b51cc6eee62f2615531b3587e4c3aa60c610ed9831cc2d56082b0af085f0c17860c03047685cf412ba0b191c2e87ba3db731dd504fb825e42faa1fd53dfdaa0c418de0c610bc999f043f264459056982dcc2c5616ab0647857842f8608d9058c8300c2e7991b9deac857bbc3731f710511a82e42d1a1e8d04c68563418ce1667062b8595c3b6e17b70ab78587c123e0a3f0b1f854fc167e173f04f8baae43ef21fcef55cc7f3d497215c9066285b143db20c0f5a5ca32e4db5e17d53f7eb15c4182a17930fc982f4c2c96c8410ada632e63faa816106566d2e63baa16350656a058410bda4b9f83085ab42b961653745c87754106acb50f45cf22e53862085ee45cc303c12f2486f37d785e0c115e1ed9301e682e779b20c790462833143c8a0b454aec85efc3f7e17670fb385d5c3eae1e7704bb833bc193e0a9f0e9f85afc3d7eae510f2fa6f6410fe090f053c879e42c5e1eaf7dd496ebc3fbe68f733d7830d43fca0c15067482ba4c7a60c610bc98214c14a61f9306298594c16e6164b0f65858ac2e5609b30b9987eadf7b209250be28309419b216d9313b8333c3f1e08f10ad687f0c10468a39721c875ac2ed608eb05b587dac19d60c3b062d82d6c16761e9b0f1c879c43ba21fb90f848237416d21e91349b628e62b5a1d9d3690831743eba08dd05aeaf0a416d6081b058d8596c1352a7810be885e4412e209110f188e49c780a85d0f21cc300411e2ffd97f5482dac18761e390f38877442fa21fb90ea082cec2e760a910fb5833ac2d360a5b349b87c23ffb315ad046e9b4841a3ac1a9040d830ec3c727a950fa885e4419c217190b9e8fa6c149a17b4fdecc970490ca5a83393266f66138609790b3c858bc3d5e59fb061a92194ca7e25c1393287f1411e2092d34909fe8ca2426fab050d833ac2ff60a8d0fd8998fc750195d98ad6a17642c3ad5093def6176733b21fb76ad0825e4141d99d9d56ca6b65e3b21dbf04bc8583be3b3ae51776cb2b84177e1def05cf8275c3abe1ed90b1a85c3ccf825906f76cc25e43fce59fb0afb87f1c3c1e0d0f0efbbeb643baaf3510b1a85fdbf5b3dad94b4885fdbb5b316954a8466b6611ee09790eeb6ab661386cae15188bf324ddae1de70bf385cdc116e0a770b3bbf36616eebd48de6cc7dc41446e6e90f64827242b9215450ba285b15beb20afd0b7e827f411ce0ae7046b82b5c16ee1eef04cf87cfc2b7e17bf048487b641a661f930b2585aac43720c7f1d55978cc12bddf59e1ccabe65aeb21dc90ee38779c116e6caf0eeb75d663ee2bb590bb385d5c3cee0c9f259f8242376b308010fb8acd65bab20bc90be48571c2bcefb18d9acc2c943d4e09970fd78787c2e3e1e9f0ecfaf5663db24a32eeacc28d4e39ae55905288271c112e1e97052b8335cded21ed6f2acc7dc53cb296590fea85f54b0da1ed960ac9a6bcfdfa0c610fd0a8565c2b21ec70b53a6963c2b37baf0fb86856619ce3500e0acc209c102e0bf7058788bbc2e1d9e59860087b656cb216410b739a19c13cdb6598fb8b19652cb30a67048493abc141dc659f52c87b1c3e4e16a70673a696645de1ee6f52cc7dc411e2162304848cb841a6617330f9987e4c2ca609530569831cc1716164b0f65829ac14a61fcb0ec5be1642bf21df90437827bc3bde0cf905c994aebf0b3762f2757ba165e0b217f6f42cc205c161e170f41b8916cbe0b34eaf04008313577421da5065687b3491ea0c95772893f4c132a8b510bda6be662ada1d6d04b38255c14ee1e3f0b5f916bc3db20d330b9987e4c2ca60c73044582e2c14a6d3990eea858d5fd220a5ee9ccc583d84d263d351ccca82c3bd1c39985118270d8332156d0eb68777417ba1fdd04b38759c12ae1d57053b85dbc3e3e1e3f0b5f826fdf32245af0f6c8297c1a6617330b1a87e4c2ca6160f06398222c14a6c5716f48706663ee2ee990bb385d5c3cee0c9f6c8c7ba663ee2d6990ee48771c3bce08b76c8c75a661002a019644c877542e5ab2990b9283294154e0d012d4e834cc3f260bd30b259f42b65330801564c832043cc21ec70f9385a9c14ce1567067387f1c3faa8118d64cc7dc412120d330b99822cc3f2616530ea9831cc2d561fcb06358200586e20bc90be487ba42badc8998fb8b8265fe321f27069b87ebdb231e0998fb88299c176e1e1f6c8c7fc663ee2cf196b8c8339c3aee1e9f6c8c73c663ee21567063b85c7db231d719840087dc5d6320bc90be48571df6330909069987e4cad7e15d6f58cc7dc5e6321e610f53b6463e6330801418c85c943e4a0aa72d4e890441a658319e28c85a9cad9e0d330b99822cc3f2616530ea985aac3f96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d9129577e971a0a097906877be963ee20a2372bca3415ed4a1e8d04c68563418ce1667062b8595c2f6e156f0b1f85cfc2fe2175f0638ace9412f20c0ed9d2c7b651a0a169376c28303d8b4aaf450b568217c3d9615cb0b1a87e4c2ca667c10bc982f2c2ce609ab31e99220dfe09c5a5c68285a4ddb0a16c536d7ad2e42faa1fd5375587f958ae2179304299b62c3f260c530b55820cc3a960bc367528577ddd4b1f837588833d39d4b1f0d5e9087f3bed4bfca54682b8a943e4e08974352825e42bed86a5c56285b1466c20d330b9987e4c2ca61db306398222c14a61fcb6502857dbc54bcca506738335d108af744fe52c23c4161216e76652672971a0a15c90abca2b13994b8d050638b1294198a0979041387f1c3fcef744e252e2b142a8a16c554528771c2f8e1de744226a2974642b0a5052887b1d1089b0a5f2bca8294174e179744226829610021f714612a21142ac21d610ab387b65d84a09750fe39f2f42c46ed854b128249dba4a163523a0921957ae272c133e09e18c2cc68d0504e185a4ddb0a692128909c994e2c6239905938211533621626ee92fb614146a6d8b7f2099f0454d225c1468285a4c124e083104b8878c5524a0b270fc1b17141786c6f104ec6a49611e215ad7ce2856c43ad6176b047582bac16d61f6b067585bac10360abb062d87a6c10760c512e9f87c241a4a0be155e265897784a0c0176c2828d4db16fe4133e08a9a44b82092704188581412e29225059391c1d00499225c68285a4ddb0a09394cd8a70942c4dbc25f6c2858d4d3b99c25acc5958fbd84b1fa70f869f2f56f098c25840087dc43ca209510aab87b65db0acc850600bb614badefbc563e2b1714162e0a3536c599f055f8afe41048b820c42c0a09714012c2ec43a8208a90bf087f6415722b14d7e2c23c43ad608eb238382dac19d60d05040d87a6c8425c7c5f6c2aa10410adfbc5851abb614cf822a6912e0a2f13578b59ab0ece931cb178b162376c2aab1412ea091704189b62dfc82097162e282c5df38a1d6b0bb5823ac16d61f6b067582aec18b61e9b2e9fb87141a49c5c5c68285a4d2109f9c586008588ddb0a0bb10ea0b071416d60a9b042d8e7ccba7e239970e2ddc4c2f0a720ae0e2c30042b5aed85040d82bec3ff60c87062894bcc2f821fc105f087a6c19d608fb059ab6b141906099d197c898cbb58b092d0f1ca3c842ce9aac5842bb2b163e1ab784c562f6a15398a1e610f6387c9c14ce15670bb3b95e51a0a16930f6ca9ec3398bf4c50be385cdc3f6ef74504bb7d317caf298c50fb387d5c19de1d3f056fa1317caf28d050b49bb615dd6198c58b11b7c15e18a0c6305b3bdd13e18b8d050b49bbd155e8a0c714e22828d416b208d90faca85c536a28b44f7a2c209d1e89af45c68285a4d38618f458afbbdd16180215ad0638a2d1418520a290b14878a42fce16770bbb827b42fda8d05201f8775b168b15ad0b11a51150a8a0ba30b76877b53a8a716b46828270ddb0ab308cea2f95e51a0a09c30b49bb615f70a155f0b12834353462a8110eeaa28c30a8b15ad0b11a34156c8a0c3d051e858f4d2d6d1450b2f834358b41d1458b4a8783d1a0aed8504bca71142c6a1f59046c8d09c119e178f04c88b1e4144a4318db22e34142d26ed857e22ba915f48a16255d427e917caf28d050b49834354361ea45f2bca34142d2609796922834354f61d245c68285a4ddb0a0b590b12a2d057889fc458f6ca3113788b8d0504bca71171a0a16930686ae8c507a18c45c6828270c2d260d0d52226511616aec445040b69116106adad8e222e341412f2e579468285a4c3db20d0d4e18a5ec5c2e188458f6482724198a16c519b0834cc2e661f930b29876cc18e6088b052987f2d1f0aca05040b63e178f0aca050f076de17db0a5ddf2d5f9cdac5da2d780e3c2fae15940a0b0efdc2e34142d26ed8570108557bd70bca052cfd8775d470a8d050b49bb6141a1ab0a10bfb68e171a0a16950686a34142d26ed850b1ab2463db0b0c010ad6b95e51a0a1693059282a942d4a09a50f0e85a9c3d2e1f370bd78247c3e3e089f054f8267c2b3e081f7b4283314ad9e0d330b99822cc3f2616530ea985aac3f960c6b0686bd50595420a1efb42c7b651a0a09c30b49834353862e888e342f95e51a0a169340b86ea173a4217f6ed42c20043ee2e57905288794412a209c70ef38225c3d2e0a570aab85d5c19ae17970ff387b65010a621f0ecbb3216146a653f243299f05890a08570f86af484122dc485848baf5c4e5821f7946828270c2d26692138b19c994586a0b170442a42163f060bc30f9c8e3cc2d5580858686a3413fe0b158f046c9becbbe0b16230b468298c14ce0a5705db87edc12de1e1f0f1f824fc3e7e08bf6182833142d8a3361069985ccc3f26165306398222c14a61fcb468283434cc5e0a0ee182c7b651a0a0d0d46828270c2d269c31062f828d51ee18d05f2bca64143cc21ec70ee387c9c14ce15670bb38339c174e75cf0f7366417caf2b2050bdf87efc3ece17570fab879dc12ee08ef06778327c153e153f0e9f85afc3d7e0adf043f833e4191af861066285b1466c20d330b9987e4c2ca61db306398222c14a61fcb7902b2816cc5e08ad46bc7c817caf22cb0d902f95e56ff215ef04ef829fc157e0cbf063f87b5c3b7e0bbf0ecf877bc173e09d7047b8279c3eee170f0f6cb00143d9209c9066285b1466c2e159069985ccc115a1f930b29876cc18e6088b052987f2d1af1c0059198a7fe43abee6e10506abc433ff31635329f9c9bc187ee5790506a0ac36ff30c010ad6b95e41726fb797afc8772418520a290b14878a42f8e1de70bf382cdc2e6e08b70bdb829dc2cee0b770bbb827b42fda1eb7067c832343db263af0eeb9b2bca7bdf5f98ad68588dcaf26ed70f6482724198a16c548fca1be4143a15fd0efe87e8c2dce16d70f6f833e4191a6b70c8fcc77742aae0c7705b785c7c2c7e15bf38e68cd843baa0d330b9987e4c2ca61db306398222c14a61fcb46bc8783b0df308f10b11aabe42bf2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaf90b7c827e42e4e08a70f8b8325c166e096f0eb782dbc11de0aef0b7787bc41646166f04fb825e418e21ed9634285b1581caf8e5457298f4c18c2179305298554c3f2616530ea982b4c16e6088b05c585aac2b16082b05e185f0d0dca0ba5064e82c743c2a09cf048c87de413c21595064a85d95958a1e6ec372e3415db0a08ed0bc182e0c165e1e6f05bcaa10315cb0801468285a4c6cd6cce57e72877a47576252b1a957f3971a0a169304b98c8943aa61e8b15cc733971a0a16931b1485a2c3d1609530ea9856ac12e62bf30be17e397db0a0c6f0b1a99f0491060c8f23678594c3da61f7304959281c2bc20c611d8570397caf28d050b49bb6143baa17d50feab15c4cf827bfb063785e4c88b20c610fc98323c15a60b730b9585aac2bc217c3058c82c743c05cb65f2bcb65942f7e1fbf0bb387d9c2eae1f5704bb833bc2a7e1d3f0b5f87afc15be9ca57ab2833150989f565c5628cd85caf28d050b49bb6153c821fdf0b1787de5d081d9658511a34142d26ed856f82aa99412da1ddd05ee87f74154609670eb38255c3aae0a770bb7826fc175a09237cc88297c3db216350b07825e5b4ca1f930bc9834cd8ae23361672876997caf28d050b49a5e4354cb0a2377d282bf4194608e705738235c15ae0b770f77856fc2f5a0a6d468285a4dbf4a21b9191285aac3d5615ab0fc98314c12a61793069982c2c2d16336157a28257c3db2e5794682bb6141a1e63d30b1a99f058ae21f15244185994109e) (ReplayFast.packedGroup 3 0x234141a1a080172bca34150c2a09810ee482f242f921fc90ae382f1c2bce0be7049b834dc3b6e0bb7043b831dc3cee15770ebb85add042215d7730a87b65caf28d050b49bb6155a61e6158b628cd8463121ee8c30ac2005caf2fbe50b9287c94194a0aa70f5385a5c132e08b705d787ebc2c3e1e1f058f85c7c193e169f0f4f87fbc3bee8d0504e185a4ddb0a09796ff2877558d1217d50fea82cb43d9215c92d4e9a68c1a660b330f6c9b62c3f260c530b55820cc3a960bc37ff2bba94183dffe58f86af4842b9ddfe5c68285a4c3c2a088b054585a2c3f26165304a9834cc175615cb0ad58cd8568a1fbe58fb88288dcaf28d050b49b2d943c12))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116)) (b8 : f 8 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b52 : f 52 = false) (b56 : f 56 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b80 : f 80 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 52, 65, 73, 97, 99, 104, 112, 136, 145, 153, 160, 168, 193, 200, 207, 233] := by
    by_contra hno
    have : (pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 104 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 233).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h52, h65, h73, h97, h99, h104, h112, h136, h145, h153, h160, h168, h193, h200, h207, h233]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b26 b32 b36 b48 b49 b52 b56 b68 b72 b76 b80 b84 b96 b100 b103 b116


namespace Packed32Bank.L2Data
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
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
